"""Search all one-face perturbations of specified codimension with proof-tree receipts."""
import argparse
import json
from itertools import combinations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from face_rebuild import HERE,sources,latest,closure


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("group",choices=["archive","controls"])
    ap.add_argument("--codim",type=int,default=2)
    ap.add_argument("--target",type=int,required=True)
    ap.add_argument("--nodes",type=int,default=800)
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--count",type=int)
    ap.add_argument("--cases",type=Path,help="JSON list of individual case identifiers")
    args=ap.parse_args()
    requested=set(json.loads(args.cases.read_text())) if args.cases else None
    bank=sources(args.group)
    names=list(bank)[args.start:args.start+args.count if args.count else None]
    out=HERE/f"patches-{args.group}-c{args.codim}.jsonl"
    old=latest(out)
    csc=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")
    with TemporaryDirectory() as tmp,out.open("a",encoding="utf8") as result:
        work=Path(tmp);exe=work/"patch.exe";data=work/"input.txt"
        subprocess.run([str(csc),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"PatchSearch.cs")],check=True)
        jobs={}
        with data.open("w",encoding="ascii") as fp:
            for name in names:
                d,p,core=bank[name]
                for axes in combinations(range(d),args.codim):
                    mask=sum(1<<i for i in axes)
                    for side in range(1<<len(axes)):
                        k=f"{name}-{'_'.join(map(str,axes))}-{side}-{args.target}"
                        if requested is not None and k not in requested:continue
                        if old.get(k,{}).get("status") in ("excluded","witness"):continue
                        row=dict(id=k,donor=name,dim=d,axes=axes,face=side,target=args.target)
                        bits=sum(1<<a for j,a in enumerate(axes) if (side>>j)&1)
                        print(k,d,args.target,args.nodes,mask,bits,",".join(map(str,p)),file=fp)
                        jobs[k]=row
        print("cases",len(jobs),flush=True)
        with subprocess.Popen([str(exe),str(data)],stdout=subprocess.PIPE,text=True,encoding="ascii") as proc:
            totals={}
            for line in proc.stdout:
                k,code,nodes,data=line.strip().split()
                row=jobs[k]
                row["nodes"]=int(nodes)
                row["status"]={"-1":"excluded","1":"witness","0":"open"}[code]
                if code=="-1":row["tree"]=data
                if code=="1":
                    q=list(map(int,data.split(",")));closure.cube.verify(q)
                    d,p,_=bank[row["donor"]];mask=sum(1<<a for a in row["axes"])
                    bits=sum(1<<a for j,a in enumerate(row["axes"]) if (row["face"]>>j)&1)
                    assert len(q)>args.target and max(q)<(1<<d)
                    assert all((v&mask)==bits for v in set(p)^set(q))
                    row["path"]=q
                print(json.dumps(row,separators=(",",":")),file=result,flush=True)
                totals[code]=totals.get(code,0)+1
                if sum(totals.values())%400==0:print(totals,flush=True)
            if proc.wait()!=0:raise RuntimeError("Patch search failed")
            print(totals,flush=True)


if __name__=="__main__":main()
