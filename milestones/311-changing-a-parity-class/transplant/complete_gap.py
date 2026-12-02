"""Decide marked length by branching on a common donor's remaining admissible vertices."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from repair import HERE,M,PREV
from scan import CSC,forest,load,save
from join import canonical
from witness import checked

def main(a):
    F=set(load(PREV/"high-seeds.json")["face_vertices"])
    parents=[r["vertices"] for r in load(M/"310-recombining-missing-face-snakes/trade/mixed-16-1-0-16-r189-c150-cap3000-unmarked.json")["entries"]]
    cases=[];seen=set();valid=0
    for j,q in enumerate(parents):
        for l in range(9,len(q)-a.width-8):
            r=l+a.width-1;arms=(q[:l],q[r+1:]);required=F|set(arms[0])|set(arms[1])
            try:components=forest(required,9)
            except AssertionError:continue
            valid+=1;root=max(arms,key=len);k=canonical(root,required,9)
            if k not in seen:
                seen.add(k);cases.append((j,l,r,components))
    selected=cases[a.start:a.stop]
    with TemporaryDirectory() as raw:
        w=Path(raw);exe=w/"completion.exe";p=w/"inputs";out=w/"status"
        p.write_text("\n".join("|".join(",".join(map(str,c)) for c in comps) for j,l,r,comps in selected))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Completion.cs"],check=True)
        subprocess.run(list(map(str,[exe,p,a.target,a.limit,out])),check=True)
        rows=[];found=[]
        for line in out.read_text().splitlines():
            index,result,states,vs=line.split();index,result,states=map(int,(index,result,states));j,l,r,comps=selected[index]
            case=dict(parent=j,gap=[l,r],result=result,states=states);rows.append(case)
            if result==1:
                qset={v for c in comps for v in c}|set(map(int,vs.split(",")))
                chains=forest(qset,9);assert len(chains)==1
                q=chains[0];checked(q,9);assert len(q)>a.target and {v for v in q if v<32}==F
                rec=dict(edges=len(q)-1,vertices=q,case=case,whole_face=True);found.append(rec)
                if len(q)>192:save(HERE.parent/"longer-snake.json",rec)
        assert len(rows)==len(selected)
        prefix=f"completion-width{a.width}-target{a.target}-{a.start}-{a.start+len(selected)}-cap{a.limit}"
        ret=dict(width=a.width,target=a.target,valid_placements=valid,distinct=len(cases),
            case_slice=[a.start,a.start+len(selected)],exhausted=sum(r["result"]==0 for r in rows),
            capped=sum(r["result"]<0 for r in rows),attained=len(found),states=sum(r["states"] for r in rows),
            examples=found,cases=rows)
        save(HERE/(prefix+".json"),ret)
        print({k:v for k,v in ret.items() if k not in ("examples","cases")},flush=True)

if __name__=="__main__":
    p=ArgumentParser();p.add_argument("width",type=int);p.add_argument("target",type=int)
    p.add_argument("start",type=int);p.add_argument("stop",type=int);p.add_argument("--limit",type=int,default=20000)
    main(p.parse_args())
