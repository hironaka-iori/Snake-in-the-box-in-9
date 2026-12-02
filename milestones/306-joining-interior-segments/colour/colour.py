"""Construct cube snakes from projected walks by colouring antipodal pairs in a three-cube."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(ROOT/"milestones/305-rebuilding-the-middle/translated"))
from slide import banks,CSC,key

def project(q,axes,n):
    keep=[a for a in range(n) if not axes>>a&1]
    return [sum((v>>a&1)<<j for j,a in enumerate(keep)) for v in q]

def main(a):
    group={"control8":"q8","control9":"records"}.get(a.group,a.group)
    donors,ids,refs,_,dim=banks(group)
    if a.group=="control8":
        path=ROOT/"milestones/276-partners-of-optimal-arms/input-arms.json"
        donors=[json.loads(path.read_bytes())["published"]["Carlson"]["geometric_vertices"][:-1]]
        ids=["Carlson-97-prefix"]
    if a.group=="control9":
        donors=[donors[0][:-1]]
        ids=["record-0-190-prefix"]
    end=min(len(donors),a.stop or len(donors));last=min((1<<dim)-1,a.last)
    assert 0<=a.start<end and 0<=a.first<=last
    name=f"{a.group}-{a.mode}-{a.start}-{end}-axes{a.first}-{last}-cap{a.cap}"
    if a.four:name+="-four"
    rows=[];hits=[]
    with TemporaryDirectory() as raw:
        work=Path(raw);ex=work/"colour.exe";bank=work/"bank";out=work/"result"
        bank.write_text("\n".join(",".join(map(str,q)) for q in donors)+"\n",encoding="ascii")
        digest=sha256(bank.read_bytes()).hexdigest()
        src=HERE/"Colour.cs"; extra=[]
        if a.four:
            src=work/"Kernel.cs"
            kernel=(HERE/"Colour.cs").read_text().replace("class Colour {","partial class Colour {").replace("baseDim=n-3","baseDim=n-4").replace("if(pop[axes]!=3)","if(pop[axes]!=4)").replace("Solve();","Solve4();").replace("var donors=File.ReadAllLines","Setup4();var donors=File.ReadAllLines")
            src.write_text(kernel,encoding="ascii");extra=[HERE/"Four.cs"]
        solver_hash=sha256(src.read_bytes()).hexdigest()
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{ex}",src,*extra],check=True)
        subprocess.run(list(map(str,[ex,bank,dim,a.cap,a.mode,a.start,end,a.first,last,out])),check=True)
        shapes=set()
        for line in out.read_text().splitlines():
            parts=line.split()
            if parts[0]=="ROW":
                row=list(map(int,parts[1:]));assert row[2]==sum(row[3:7]);rows.append(row);continue
            assert parts[0]=="PATH"
            idx,axes,i,j,axis=map(int,parts[1:6]);q=list(map(int,parts[6].split(",")))
            pos={v:t for t,v in enumerate(q)}
            assert len(pos)==len(q) and all(0<=v<1<<dim for v in q)
            assert all((u^v).bit_count()==1 for u,v in zip(q,q[1:]))
            assert all(abs(pos.get(v^(1<<a),t)-t)<=1 for t,v in enumerate(q) for a in range(dim))
            trace=project(donors[idx],axes,dim)
            if a.mode=="two":
                trace=trace[:i+1]+[trace[i]]+trace[i+1:j+1]+[trace[j]]+trace[j+1:]
            elif a.mode!="baseline":
                shift=0 if axis==-1 else 1<<axis
                trace=trace[:i+1]+[v^shift for v in trace[i:]]
            assert trace==project(q,axes,dim)
            k=key(q)
            if k in shapes:continue
            shapes.add(k)
            hit=dict(donor=ids[idx],axes=[t for t in range(dim) if axes>>t&1],insert_after=[i,j],
                     base_axis=axis,edges=len(q)-1,archive=refs.get(k),vertices=q)
            hits.append(hit)
            if dim==9 and len(q)>=193:(HERE.parent/"longer-snake.json").write_text(json.dumps(hit)+"\n")
    total=[sum(row[k] for row in rows) for k in range(1,8)]
    report=dict(group=a.group,mode=a.mode,input_sha256=digest,source_sha256=sha256((HERE/"Colour.cs").read_bytes()).hexdigest(),
                requested=[a.start,end],axes_masks=[a.first,last],cap=a.cap,columns=["donor","triples","projections","loops","uncolourable","unfinished","colourable","search_nodes"],
                totals=total,rows=rows,witnesses=hits,complete_negative=len(rows)==end-a.start and total[4]==total[5]==0)
    if a.four:
        report.update(omitted=4,kernel_sha256=solver_hash,four_sha256=sha256((HERE/"Four.cs").read_bytes()).hexdigest())
        report["columns"]=["donor","axis_sets","projections","direct_conflicts","unsatisfiable","unfinished","satisfiable","search_nodes"]
    (HERE/(name+".json")).write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="ascii")
    print(name,total,[(h["edges"],h["archive"]) for h in hits[:4]],flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("group",choices=["q8","records","short","control8","control9"])
    p.add_argument("mode",choices=["end","private","all","two","baseline"])
    p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int)
    p.add_argument("--first",type=int,default=0);p.add_argument("--last",type=int,default=511);p.add_argument("--cap",type=int,default=100000)
    p.add_argument("--four",action="store_true");main(p.parse_args())
