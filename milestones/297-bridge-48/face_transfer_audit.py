"""Verify the complete facet exclusions using archived decisions and actual cube vertices."""
from functools import cache
import gzip
from hashlib import file_digest, sha256
from io import BytesIO
from itertools import combinations
import json
from pathlib import Path
from zipfile import ZipFile

from face_audit import propagate


HERE = Path(__file__).resolve().parent
M = HERE.parent
CHECKED = {}


@cache
def read(path):
    return json.loads(path.read_bytes())


def path_for(pattern):
    path, = M.glob(pattern)
    return path


def proof(row, folder, volume=None):
    assert row["status"] == "excluded" and row["replay"].startswith("VERIFIED UNSAT ")
    assert row["proof"] == row["cnf_sha256"] + ".lrat.gz"
    key = row["cnf_sha256"]
    if key not in CHECKED:
        if volume:
            with ZipFile(folder/volume) as archive:
                compressed = archive.read(row["proof"])
        else:
            compressed = (folder/row["proof"]).read_bytes()
        with gzip.GzipFile(fileobj=BytesIO(compressed)) as stream:
            assert file_digest(stream, "sha256").hexdigest() == row["raw_sha256"]
        CHECKED[key] = dict(compressed_sha256=sha256(compressed).hexdigest(),
                            raw_sha256=row["raw_sha256"], replay=row["replay"])


def word(path):
    def normal(sequence):
        labels = {}
        return bytes(labels.setdefault((a^b).bit_length()-1,len(labels))
                     for a,b in zip(sequence,sequence[1:]))
    return min(normal(path),normal(path[::-1])).hex()


def upper_patterns(path):
    fixed = set(path)
    near = {v:{v^(1<<i) for i in range(8)} for v in range(256)}
    interior = set(path[1:-1])
    candidates = sorted(v for v in range(256) if v not in fixed and not near[v]&interior
                        and not {path[0],path[-1]} <= near[v])
    undominated = [v for v in candidates if not near[v]&fixed]
    assert all(v not in near[w] for v,w in combinations(undominated,2))
    result = set()
    for mask in range(1<<len(candidates)):
        occupied = fixed | {v for i,v in enumerate(candidates) if mask>>i&1}
        links = {v: near[v]&occupied for v in occupied}
        if any(len(s)>2 for s in links.values()):
            continue
        isolated = {v for v,s in links.items() if not s}
        if len(isolated)>2:
            continue
        ends = [v for v,s in links.items() if len(s)==1]
        if len(ends)!=2:
            continue
        run = [min(ends)]
        for v in run:
            run.extend(links[v]-set(run))
        if set(run)|isolated != occupied:
            continue
        if run.index(path[0])>run.index(path[-1]):
            run.reverse()
        start = run.index(path[0])
        assert run[start:start+len(path)]==path
        result.add((tuple(run),tuple(sorted(isolated))))
    return result


def verify_282(key):
    directory = path_for("282-*/geometry.json").parent
    geo = read(directory/"geometry.json")[key]
    p = geo["middle"]
    assert word(p)==key
    patterns = [(tuple(a["run"]),tuple(a["terminal_returns"])) for a in geo["patterns"]]
    assert len(set(patterns))==len(patterns) and set(patterns)==upper_patterns(p)
    cover = read(directory/"coverage.json")["rows"][key]
    assert cover["upper"]<=191 and set(cover["parities"])=={"0","1"}
    prior = read(path_for("278-*/all-middle-port-coverage.json"))
    for par, details in cover["parities"].items():
        parity = int(par)
        assert details["excluded"]
        if "method" in details:
            assert details["method"]=="full-cube proof"
            row = read(directory/"full-192.json")[key][par]
            assert (row["target"],row["majority"],row["required"],row["forbidden"])==(192,parity,[],[])
            proof(row,directory/"proofs")
            continue
        reasons = {}
        for i,(run,returns) in enumerate(patterns):
            for subset in (1,2,3):
                ports = {v for j,v in enumerate((run[0],run[-1])) if subset>>j&1}
                ends = ({run[0],run[-1]}-ports)|set(returns)
                tag = f"{i}-{subset}-{par}"
                if len(returns)>len(ports):
                    reason = "more returns than departing tails"
                elif any(v.bit_count()%2!=parity for v in ends):
                    reason = "wrong parity at forced endpoint"
                elif len(ports)==2 and not returns and word(run) in prior["rows"]:
                    old = prior["rows"][word(run)]
                    assert old["excluded_192"] and all(s["status"]=="excluded" for s in old["parity"].values())
                    reason = "Round 278 two-crossing middle"
                else:
                    row = read(directory/"returns.json")[key][tag]
                    if row["status"] == "excluded":
                        proof(row,directory/"return-proofs")
                    else:
                        child_group = read(directory/"neighbours.json")[key][tag]
                        vertical = ports | set(returns)
                        allowed = (set(range(256)) - set(run) - set(returns)) | vertical
                        neighbours = {v: sorted(w for w in allowed if (v^w).bit_count()==1)
                                      for v in vertical}
                        port = min(vertical,key=lambda v:(len(neighbours[v]),v))
                        expected = [str(w) for w in neighbours[port]]
                        if port not in returns and len(ends)<2 and (port^256).bit_count()%2==parity:
                            expected.append("empty")
                        assert port == child_group["port"] and expected == child_group["expected"]
                        assert set(expected) == set(child_group["rows"])
                        for child in child_group["rows"].values():
                            proof(child,directory/"return-proofs")
                    reason = "excluded"
                reasons[tag] = reason
        assert reasons==details["branches"]
    return [p]


@cache
def original(source):
    fields = source.split("/")
    rnd = int(fields[0])
    if rnd in (280,284):
        folder = path_for(f"{rnd}-*/decisions.json").parent
        row = read(folder/"decisions.json")[fields[2]]
        assert set(row["cases"])=={"0","1"}
        for k,case in row["cases"].items():
            assert (case["majority"],case["target"],case["required"],case["forbidden"])==(int(k),192,[],[])
            proof(case,folder/"proofs")
        return [row["core"]]
    if rnd==282:
        return verify_282(fields[2])
    assert rnd==292
    ledger = path_for(f"292-*/compact/{fields[2]}")
    rows = [r for r in map(json.loads,ledger.read_bytes().splitlines()) if r["id"]==fields[3]]
    row, = [r for r in rows if r["status"]=="excluded"]
    assert row["target"]==192 and row["dimension"]==9 and row["seed"].startswith("191-")
    src = read(M.parent/"work"/"bank9.json")[int(row["seed"].split("-")[1])]["vertex_sequence"]
    proof(row,ledger.parent,row["volume"])
    return [src[a:b+1] for a,b in row["blocks"]]


def permute(v, axes, shift=0):
    return shift ^ sum((1<<j) for i,j in enumerate(axes) if v & (1<<i))


def valid(path):
    assert len(path)==len(set(path))==192 and min(path)>=0 and max(path)<512
    assert all(((v^w).bit_count()==1)==(j==i+1) for i,v in enumerate(path)
               for j,w in enumerate(path) if j>i)


def main():
    transfer = read(HERE/"face-transfers.json")
    groups = read(HERE/"faces-archive.json")
    catalogue = read(HERE/"face-archive-isometries.json")
    assert catalogue["catalogue_sha256"]==sha256((HERE/"faces-archive.json").read_bytes()).hexdigest()
    bank = read(M.parent/"work"/"bank9.json")
    complete = {}
    checked = set()
    for i,record in transfer["records"].items():
        if record["status"]=="open":
            continue
        assert record["status"]=="published-exclusion" and record["matches"]
        group = groups[int(i)]
        name,axis,side = group[0]
        assert group[0]==record["representative"] and len(group)==record["occurrences"]
        coords = [j for j in range(9) if j!=axis]
        original_paths = {}
        for family,occ in record["matches"].items():
            assert family=="R"+occ["source"].split("/")[0]
            blocks = original(occ["source"])
            assert len(blocks)==1 and occ["additional"]==0 and sorted(occ["axes"])==list(range(9))
            src = blocks[0][::-1] if occ["reversed"] else blocks[0]
            literal = [permute(s,occ["axes"],occ["xor"]) for s in src]
            assert (literal[0],literal[-1],len(src)-1)==(occ["first"],occ["last"],occ["edges"])
            original_paths[family] = literal
        for (member,target_axis,target_side),(offset,axes) in zip(group,catalogue["maps"][int(i)],strict=True):
            target = bank[int(member.split("-")[1])]["vertex_sequence"]
            if member not in checked:
                valid(target)
                checked.add(member)
            tc = [j for j in range(9) if j!=target_axis]
            assert sorted(axes)==list(range(8))
            full = [0]*9
            full[axis] = target_axis
            for c,a in zip(coords,axes): full[c] = tc[a]
            shift = ((side^target_side)<<target_axis) | sum(1<<tc[j] for j in range(8) if (offset>>j)&1)
            representative = bank[int(name.split("-")[1])]["vertex_sequence"]
            rep_face = {v for v in representative if (v>>axis)&1==side}
            face = {v for v in target if (v>>target_axis)&1==target_side}
            assert {permute(v,full,shift) for v in rep_face}==face and len(face)==record["fixed"]
            pins,possible,_,_ = propagate(9,target,[],target_axis,target_side)
            assert len(pins)==record["forced"] and pins<=set(target)<=possible
            for literal in original_paths.values():
                placed = [permute(v,full,shift) for v in literal]
                assert set(placed)<=pins
                start = min(target.index(placed[0]),target.index(placed[-1]))
                assert target[start:start+len(placed)] in (placed,placed[::-1])
        complete[i] = dict(occurrences=len(group),sources=[m["source"] for m in record["matches"].values()])
    assert len(complete)==14 and sum(r["occurrences"] for r in complete.values())==119
    result = dict(classes=complete, donors=len(checked), labelled=119,
                  original_proof_files=CHECKED, original_proof_files_checked=len(CHECKED),
                  source_coverage="Proof bytes checked against the archived replay digests; R278 inherited decisions referenced.")
    (HERE/"face-transfers-audit.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print(len(complete),"classes,",result["labelled"],"labelled faces,",len(checked),"attaining donors,",
          len(CHECKED),"original proof files")


if __name__=="__main__":
    main()
