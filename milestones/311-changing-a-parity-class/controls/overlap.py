"""Exact one-parity overlaps of each 96-edge Q8 donor with Carlson's 98-edge construction."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/"297-bridge-48"))
from patch_audit import CSC,valid


def main():
    carlson=json.loads((M/"276-partners-of-optimal-arms/input-arms.json").read_bytes())["published"]["Carlson"]["geometric_vertices"]
    donors=[r for r in json.loads((M/"248-rooted-arm-capacity/parents.json").read_bytes())["rows"] if r["edges"]==96]
    rows=[r["path"][offset::2] for r in donors for offset in (0,1)]
    results=[]
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"overlap.exe";jobs=w/"jobs"
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"Overlap.cs")],check=True)
        jobs.write_text("".join(",".join(map(str,p))+"\n" for p in [carlson,*rows]),encoding="ascii")
        for line in subprocess.check_output([str(exe),str(jobs)],text=True).splitlines():
            i,p,best,number,code,shift=map(int,line.split())
            axes=[(code>>(3*(7-j)))&7 for j in range(8)]
            assert sorted(axes)==list(range(8))
            q=[sum((((v^shift)>>j)&1)<<k for k,j in enumerate(axes)) for v in carlson]
            valid(q,8)
            intersection=set(rows[i]).intersection(q)
            assert len(intersection)==best
            assert all((sum(((v>>k)&1)<<j for k,j in enumerate(axes))^shift).bit_count()%2==p for v in intersection)
            results.append(dict(donor=donors[i//2]["donor_index"],parity_offset=i%2,target_parity=p,
                                maximum_shared=best,minimum_omissions=len(rows[i])-best,attaining_isometries=number,
                                selected_axes=axes,translation=shift,omitted=sorted(set(rows[i])-intersection),
                                aligned_98_vertices=q))
    report=dict(isometries_per_source=10321920,source_donors=len(donors),comparisons=results)
    (HERE/"eight-overlaps.json").write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="ascii")
    print([(r["donor_index"],[min(s["minimum_omissions"] for s in results if s["donor"]==r["donor_index"] and s["parity_offset"]==k) for k in (0,1)]) for r in donors],flush=True)


if __name__=="__main__":main()
