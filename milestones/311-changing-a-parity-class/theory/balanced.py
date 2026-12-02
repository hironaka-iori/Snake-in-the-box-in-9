"""Count actual 122-site candidate facets in each complete pair of 61-site layer families."""
import gzip
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from layers61 import HERE,MILESTONES,Cube,quotient,stabiliser
from face_pairs import CSC


def main():
    start,stop,lower_case,upper_case,limit=map(int,sys.argv[1:6])
    old=MILESTONES/"310-recombining-missing-face-snakes"/"theory"/"Facet122.cs"
    source=HERE/"Arbitrary.cs"
    sat=json.loads((MILESTONES/"308-rebuilding-two-arms"/"theory"/"saturated.json").read_bytes())["7"]["orbits"]
    q7=Cube(7);q8=Cube(8);reps=[int(x["mask"]) for x in sat]
    allm=set().union(*(q7.orbit(a) for a in reps))
    jobs=[]
    for a in reps:
        for b,weight in quotient(allm,stabiliser(q7,a)):
            saturated=not((a&b)&(q7.degree_two(a)|q7.degree_two(b))) and q8.forest(a|(b<<128))
            jobs.append((a,b,saturated,weight))
    assert len(jobs)==908
    end=min(stop,len(jobs));stem=f"balanced-{start}-{end}-{lower_case}-{upper_case}"
    low=(1<<64)-1
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp);data=tmp/"jobs";base=tmp/"Base.cs";exe=tmp/"balanced.exe";w=tmp/"witness";log=tmp/"counts"
        data.write_text("".join(f"{a&low} {a>>64} {b&low} {b>>64} {int(s)}\n" for a,b,s,_ in jobs))
        base.write_text(old.read_text().replace("class Facet122","partial class Facet122"),encoding="ascii")
        subprocess.run([str(CSC),"/nologo","/optimize+","/main:ArbitraryRoot","/out:"+str(exe),str(base),str(source)],check=True)
        subprocess.run(list(map(str,[exe,data,w,log,start,end,lower_case,upper_case,limit])),check=True)
        codes=[list(map(int,line.split())) for line in log.read_text().splitlines()]
        assert len(codes)==end-start
        with w.open("rb") as src, (HERE/(stem+".txt.gz")).open("wb") as dest:
            with gzip.GzipFile(filename="",mode="wb",fileobj=dest,mtime=0) as compressed:
                shutil.copyfileobj(src,compressed)
    counts=[sum(row[j] for row in codes) for j in range(2,5)]
    record=dict(start=start,end=end,case_range=[lower_case,upper_case],sample_limit_per_pair=limit,counts=counts,
                base_source=hashlib.sha256(old.read_bytes()).hexdigest(),source=hashlib.sha256(source.read_bytes()).hexdigest(),
                rows=[dict(index=i,lower=str(jobs[i][0]),upper=str(jobs[i][1]),saturated=jobs[i][2],weight=jobs[i][3],
                           passed_initial_screen=bool(p),ordinary=z,single=s,double=d) for i,p,z,s,d in codes])
    (HERE/(stem+".json")).write_text(json.dumps(record,separators=(",",":"))+"\n")
    print(stem,counts,"initially feasible",sum(row[1] for row in codes),flush=True)


if __name__=="__main__":main()
