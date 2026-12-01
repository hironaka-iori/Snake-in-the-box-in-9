"""Rebuild both tails around the connectors contributed by 190-edge donors."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import middle_capacity
import argparse
import json
from search import HERE, closure, ProofVolumes


def token(path):
    return "".join(map(str,closure.shape(path)))


def digest(value):
    return sha256(json.dumps(value,separators=(",",":")).encode("ascii")).hexdigest()


def catalogue():
    bank = closure.donors()
    seed = bank["changed-9"][1]
    anchors = defaultdict(list)
    pins = {}
    seen = {}
    for job in closure.cases("changed-9",9,seed,16,80,12):
        blocks = job["blocks"]
        if len(blocks)!=2:
            continue
        s = job["start"]
        a,b = max(blocks,key=lambda ab:ab[1]-ab[0])
        anchor = seed[a:b+1]
        pins[s] = {seed[i] for lo,hi in blocks for i in range(lo,hi+1)}
        seen[s] = set()
        for seq in (anchor,anchor[::-1]):
            edges = closure.edges(seq)
            signature,axes = closure.signature(edges)
            short = closure.signature(edges[:12])[0]
            anchors[short].append((s,seq,signature,axes))
    reps = {}
    contributing = defaultdict(set)
    donors = [(key,p) for key,(dim,p) in bank.items() if key.startswith("190-") and dim==9]
    assert len(donors)==1042
    for key,path in donors:
        assert len(path)==191 and max(path)<512
        closure.cube.verify(path)
        word = closure.edges(path)
        # The 12-transition signature is an inexpensive necessary prefilter.
        # Only an exact signature of the whole longer run can prescribe a map.
        for i in range(len(word)-11):
            prefix = closure.signature(word[i:i+12])[0]
            for s,seq,signature,axes in anchors.get(prefix,()):
                if i+len(signature)>len(word):
                    continue
                candidate,old_axes = closure.signature(word[i:i+len(signature)])
                if candidate!=signature:
                    continue
                unused = sorted(set(range(9))-set(old_axes))
                for rest in permutations(sorted(set(range(9))-set(axes))):
                    mapping = dict(zip(old_axes,axes))
                    mapping.update(zip(unused,rest))
                    perm = tuple(mapping[j] for j in range(9))
                    shift = seq[0]^sum(1<<perm[j] for j in range(9) if path[i]&(1<<j))
                    image = closure.affine(path,word,perm,shift)
                    assert image[i:i+len(seq)]==seq
                    if not pins[s].issubset(image):
                        continue
                    contributing[s].add(key)
                    mask = sum(1<<v for v in image)
                    if mask in seen[s]:
                        continue
                    seen[s].add(mask)
                    indices = [j for j,v in enumerate(image) if v in pins[s]]
                    p = image[indices[0]:indices[-1]+1]
                    k = token(p)
                    entry = reps.setdefault(k,dict(path=p,windows={},donor=key,start=s,
                                                   perm=perm,translation=shift,indices=[indices[0],indices[-1]],
                                                   path_sha256=digest(p)))
                    entry["windows"][s] = entry["windows"].get(s,0)+1
    totals = {s:len(v) for s,v in seen.items()}
    assert sum(totals.values())==sum(sum(r["windows"].values()) for r in reps.values())
    return dict(donors=len(donors),donor_bank_sha256=digest(donors),images=totals,
                contributing_donors={s:len(contributing[s]) for s in seen},
                classes=reps)


def rows(path):
    if not path.exists():
        return {}
    return {r["id"]:r for r in map(json.loads,path.read_bytes().splitlines())}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("seconds",type=int)
    args=parser.parse_args()
    ledger=HERE/"short-middles.json"
    if ledger.exists():
        data=json.loads(ledger.read_bytes())
    else:
        data=catalogue()
        ledger.write_text(json.dumps(data,separators=(",",":"))+"\n")
    catalogue191=json.loads((HERE/"middles.json").read_bytes())
    verified191=rows(HERE/"middle-decisions.jsonl")
    output=HERE/"short-middle-decisions.jsonl"
    current=rows(output)
    pack=ProofVolumes(HERE/"short-middle-proofs.zip")
    print("images",data["images"],"classes",len(data["classes"]),flush=True)
    with TemporaryDirectory() as tmp, output.open("a",encoding="utf8") as log:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        for k,entry in data["classes"].items():
            if current.get(k,{}).get("status") in ("excluded","witness","transferred","capacity"):
                continue
            path=entry["path"]
            assert token(path)==k and digest(path)==entry["path_sha256"]
            old=verified191.get(k,{})
            if old.get("status")=="excluded":
                assert token(catalogue191[k]["path"])==k and old["target"]==192
                assert old["replay"].startswith("VERIFIED UNSAT")
                result=dict(id=k,status="transferred",target=192,source="middle-decisions.jsonl",
                            source_cnf=old["cnf_sha256"],source_proof_sha256=old["raw_sha256"])
            else:
                job=dict(path=path,dimension=9,id=k,blocks=[(0,len(path)-1)],target=192)
                result=middle_capacity.decide(job,args.seconds,work,tools,pack)
            log.write(json.dumps(result,separators=(",",":"))+"\n")
            log.flush()
            current[k]=result
            if result["status"]=="witness":
                break
    print(dict(Counter(r["status"] for r in current.values())),flush=True)


if __name__=="__main__":
    main()
