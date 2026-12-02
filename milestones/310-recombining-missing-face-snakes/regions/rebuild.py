"""Reconstruct a coordinate face or all layers of one selected coordinate parity."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZIP_DEFLATED

HERE = Path(__file__).resolve().parent
PREV = HERE.parents[1] / "309-rebuilding-the-missing-face"
NATIVE = HERE.parents[1] / "297-bridge-48/PatchSearch.cs"
CSC = "C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe"
MASK = 434365980


def mutable(v, mask, bits, kind):
    return v >= 32 and ((v & mask) == bits if kind == "face" else (v & mask).bit_count() % 2 == bits)


def solve(kind, width, target, nodes, start, number):
    seeds = json.loads((PREV / "facets/seeds-185-target-185.json").read_bytes())["witnesses"]
    seeds = [r["vertices"] for r in seeds if r["edges"] == 187]
    assert len(seeds) == 16
    names = range(start, min(start+number, len(seeds)))
    groups = {}
    for axes in combinations(range(9), width):
        mask = sum(1 << a for a in axes)
        sides = [sum(((s >> i)&1) << a for i, a in enumerate(axes)) for s in range(1 << width)] if kind == "face" else [0, 1]
        for bits in sides:
            for i in names:
                frozen = bytes(sorted(v for v in seeds[i] if not mutable(v, mask, bits, kind) and v < 256))
                upper = bytes(sorted(v-256 for v in seeds[i] if not mutable(v, mask, bits, kind) and v >= 256))
                groups.setdefault((mask, bits, frozen, upper), []).append(i)
    marker = "foreach(int v in p)if((v&mask)!=bits)st[v]=1;"
    expression = "(v&mask)==bits" if kind == "face" else "colours[v&mask]==bits"
    program = NATIVE.read_text(encoding="ascii")
    assert program.count(marker) == 1
    program = program.replace(marker, "for(int v=0;v<n;v++)st[v]=(sbyte)((v>=32 && ("+expression+"))?0:-1);\n"
                              + "foreach(int v in p)if(st[v]==-1)st[v]=1;")
    stem = f"{kind}-{width}-target-{target}-nodes-{nodes}-seeds-{start}-{min(start+number,len(seeds))}"
    rows = []
    with TemporaryDirectory() as folder, ZipFile(HERE/(stem+"-trees.zip"), "w", ZIP_DEFLATED) as z:
        work = Path(folder)
        cs = work / "Regions.cs"
        cs.write_text(program, encoding="ascii")
        exe = work / "regions.exe"
        subprocess.run([CSC, "/nologo", "/optimize+", f"/out:{exe}", str(cs)], check=True)
        jobs = work / "jobs"
        with jobs.open("w", encoding="ascii") as out:
            for idx, ((mask, bits, _, _), ids) in enumerate(groups.items()):
                print(idx, 9, target, nodes, mask, bits, ",".join(map(str,seeds[ids[0]])), file=out)
                rows.append(dict(mask=mask, bits=bits, seeds=ids))
        counts = Counter()
        with subprocess.Popen([str(exe),str(jobs)], stdout=subprocess.PIPE, text=True) as proc:
            for line in proc.stdout:
                index, code, cost, data = line.split()
                j = int(index)
                r = rows[j]
                r.update(nodes=int(cost), status={"0":"open","1":"witness","-1":"excluded"}[code])
                counts[r["status"]] += 1
                if code == "-1":
                    z.writestr(str(j), data)
                if code == "1":
                    q = list(map(int, data.split(",")))
                    assert len(q) >= target+1 and len(q) == len(set(q)) and all(0 <= v < 512 for v in q)
                    assert all(((a^b).bit_count()==1)==(i+1==j) for i,a in enumerate(q) for j,b in enumerate(q[i+1:],i+1))
                    assert sum(1 << v for v in q if v < 32) == MASK
                    assert all(mutable(v, r["mask"], r["bits"], kind) for v in set(q)^set(seeds[r["seeds"][0]]))
                    r["vertices"] = q
                    print("witness",j,len(q)-1,flush=True)
            assert proc.wait() == 0
    assert sum(counts.values()) == len(rows) or target >= 192 and counts["witness"]
    report = dict(kind=kind,width=width,target=target,node_limit=nodes,source_sha256=sha256(NATIVE.read_bytes()).hexdigest(),
                  seed_indices=list(names),statuses=counts,jobs=rows)
    (HERE/(stem+".json")).write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="ascii")
    print("distinct frozen occupancies", len(rows), counts, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("kind",choices=["face","parity"])
    for name in ("width","target","nodes","start","number"):
        ap.add_argument(name,type=int)
    solve(**vars(ap.parse_args()))
