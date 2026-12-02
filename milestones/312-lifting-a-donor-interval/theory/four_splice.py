"""Exhaust the weight-four case of one free vertex switching two translated copies."""
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

from copies import HERE, LIFTS, CSC, inputs, check


def main(bank, start, stop, defects):
    dimension, paths = (4, [[0,2]]) if bank=="four-control" else inputs(bank)
    donors = paths[start:stop]
    with TemporaryDirectory() as raw:
        w = Path(raw)
        exe = w / "four.exe"
        sources = [LIFTS/"Lifts.cs", LIFTS/"Two.cs", HERE/"Copies.cs", HERE/"FourSplice.cs"]
        subprocess.run([str(CSC), "/nologo", "/optimize+", "/main:FourRoot", f"/out:{exe}", *sources], check=True)
        data, found, counts = (w/v for v in ("paths", "solutions", "counts"))
        data.write_text("".join(",".join(map(str,q))+"\n" for q in donors), encoding="ascii")
        subprocess.run([str(exe), str(data), str(dimension), str(found), str(counts), str(defects)], check=True)
        results = []
        for line in found.read_text().splitlines():
            i,e,a,b,h,k,vertices = line.split()
            i,e,a,b,h,k = map(int,(i,e,a,b,h,k))
            old = donors[i]
            lift = old[:a+1]+[v^e for v in old[a:b+1]]+old[b:]
            q = list(map(int, vertices.split(",")))
            assert len(q) == len(old)+2 and h.bit_count()==4 and q[:k]==lift[:k] and q[k+1:]==[v^h for v in lift[k+1:]]
            check(q, dimension)
            results.append(dict(donor=i+start, lifted_interval=[a,b], lift_axis=e, translation=h, corner=k, vertices=q))
        rows = [[int(s) for s in line.split()] for line in counts.read_text().splitlines()]
    assert len(rows)==len(donors) and sum(r[4] for r in rows)==len(results)
    if bank=="four-control":
        assert any(r["vertices"]==[0,4,12,13] and r["translation"]==15 for r in results)
    for r in rows:r[0]+=start
    result=dict(bank=bank,start=start,stop=stop,defects=defects,selection="star" if defects<0 else "nonstar_exact_count",rows=rows,
                columns=["donor","selected_lifts","admissible_seams","corners_tried","valid_paths"],witnesses=results)
    (HERE/f"four-{bank}-{start}-{stop}-d{defects}.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="ascii")
    print([sum(r[j] for r in rows) for j in range(1,5)])


if __name__=="__main__":
    main(sys.argv[1], *map(int, sys.argv[2:]))
