"""Recombine the missing 188-edge windows and endpoint extensions with the facet catalogue."""
import argparse
from collections import Counter
import gzip
import json
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from descend import HERE,inputs,old,join_source,dump,load


def sources(group):
    if group=="exceptions":
        bank=old.read(HERE.parents[1]/"work/bank9.json")
        for i in (127,128):
            q=bank[i]["vertex_sequence"]
            for j in range(4):yield ["191",i,j],q[j:j+189]
        return
    _,closed=old.closure()
    for i,q in enumerate(closed):
        for j in range(len(q)-188):yield ["closed",i,j],q[j:j+189]
    for name in ("joins","closure"):
        with gzip.open(HERE/"tips"/(name+"-witnesses.jsonl.gz"),"rt",encoding="utf8") as f:
            for i,line in enumerate(f):
                row=json.loads(line);yield [name,i],row["path"]
    for i,r in enumerate(old.read(HERE/"bridges-10.json")["paths"]):
        yield ["bridge",i],r["path"]


def main(a):
    last=max(int(p.name.split("-")[1]) for p in HERE.glob("level-*-summary.json"))
    sites,known,_=inputs(last+1);start=len(sites)
    prior=old.stamp(sites)
    seen=set(sites);added=[];parents=[]
    for source,q in sources(a.group):
        shape=old.shape(q)
        if shape in known:continue
        known.add(shape);old.valid(q,9);i=len(parents)
        parents.append(dict(source=source,path=q))
        for axis,side,pattern in old.sections(q):
            if pattern not in seen:
                seen.add(pattern);sites.append(pattern)
                added.append(dict(source=[i,axis,side],points=list(pattern)))
    name=f"trimmed-{a.group}-{last}"
    bankfile=HERE/(name+".json.gz")
    if not bankfile.exists():dump(bankfile,dict(prior=prior,parents=parents,facets=added))
    print(a.group,len(parents),"additional parents",len(added),"additional facets",flush=True)
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"join.exe"
        subprocess.run([old.CSC,"/nologo","/optimize+",f"/out:{exe}",join_source(w,len(sites))],check=True)
        paths,complete,counts=old.explore(sites,known,a.target,start,0,0,len(sites),w,exe)
    result=dict(prior=prior,first_new=start,inputs=len(sites),target=a.target,complete=complete,counts=counts,
                new_shapes=dict(Counter(r["edges"] for r in paths)),paths=paths)
    old.save(HERE/f"{name}-return-{a.target}.json",result)
    print(result["new_shapes"],complete,counts[-1:],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("group",choices=("exceptions","all"))
    p.add_argument("--target",type=int,default=192);main(p.parse_args())
