"""Reconstruct long snakes after exactly the specified number of omissions on one parity."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"310-recombining-missing-face-snakes/parity"))
from unrestricted import CSC,graph,orders,labelled,valid


def main(loss,start,count,step,phase):
    bank=json.loads((HERE/"classes.json").read_bytes())["classes"]
    indices=list(range(start,min(start+count,len(bank))))
    assert indices and 0<=phase<step
    src=HERE/"Extensions.cs"
    digest=sha256(src.read_bytes()).hexdigest()
    partial=HERE/"partial"
    partial.mkdir(exist_ok=True)
    def checkpoint(i):
        return partial/f"loss-{loss}-class-{i}-stride-{step}-{phase}.json"
    completed={}
    for i in indices:
        if checkpoint(i).exists():
            record=json.loads(checkpoint(i).read_bytes())
            assert record["source_sha256"]==digest
            completed[i]=record["row"]
    pending=[i for i in indices if i not in completed]
    witness=None
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"changes.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(src)],check=True)
        jobs=w/"jobs"
        jobs.write_text("".join(f"{i} "+",".join(map(str,bank[i]["points"]))+"\n" for i in pending),encoding="ascii")
        with subprocess.Popen([str(exe),str(jobs),str(loss),"192",str(step),str(phase)],stdout=subprocess.PIPE,text=True) as proc:
            for raw in proc.stdout:
                c=raw.split()
                if c[0]=="P":
                    i=int(c[1]);a=set(bank[i]["points"]);tot=Counter();trees={}
                elif c[0]=="S":
                    D=tuple(map(int,c[1].split(",")));X=tuple(map(int,c[2].split(","))) if len(c)>2 else ()
                    assert set(D)<=a and not a.intersection(X)
                    S=(a-set(D))|set(X);key=sum(1<<v for v in S)
                    tot["proposals"]+=1
                    if key in trees:continue
                    E,p=graph(S);need=max(0,192-2*(len(S)-1))
                    it,stats=orders(S,E,p,need,250000)
                    order=next(it,None)
                    trees[key]=stats["nodes"];tot["nodes"]+=stats["nodes"];tot["limited"]+=stats["cutoff"]
                    if order is not None:
                        q=next(labelled(order,E,p,192,False))
                        valid(q,9)
                        assert a-set(q)==set(D)
                        witness=dict(edges=len(q)-1,vertices=q,donor_class=i,removed=D,added=X)
                        print("verified",len(q)-1,flush=True);proc.terminate();break
                else:
                    assert c[0]=="F"
                    n,done,possible,branches,emitted=map(int,c[1:])
                    assert n==comb(96,loss) and done==len(range(phase,n,step)) and emitted==tot["proposals"]
                    row=dict(index=i,surveyed=done,surviving_starts=possible,subset_branches=branches,decisions=tot)
                    completed[i]=row
                    path=checkpoint(i)
                    interim=path.with_suffix(".tmp")
                    interim.write_text(json.dumps(dict(source_sha256=digest,row=row),separators=(",",":"))+"\n",encoding="ascii")
                    interim.replace(path)
                    print(i,done,emitted,tot["nodes"],flush=True)
            else:assert proc.wait()==0 and len(completed)==len(indices)
    result=dict(omissions=loss,first=start,count=count,stride=step,phase=phase,source_sha256=digest,
                complete_classes=[completed[i] for i in indices if i in completed],witness=witness)
    file=HERE/f"omissions-{loss}-from-{start}-count-{count}-stride-{step}-{phase}.json"
    file.write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="ascii")


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    for k in ("loss","start","count","step","phase"):ap.add_argument(k,type=int)
    main(**vars(ap.parse_args()))
