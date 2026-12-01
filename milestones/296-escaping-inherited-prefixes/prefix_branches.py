"""Partition the remaining inherited prefixes by stopping or extending a free end."""
import argparse
from collections import deque
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from escape import HERE, ProofVolumes, archives, closure, face_partition, forbidden, latest, read
from endpoint192 import branches, index, source_geometry


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--depth",type=int,default=1)
    ap.add_argument("--seconds",type=float,default=7)
    ap.add_argument("--max-jobs",type=int,default=1000)
    args=ap.parse_args()
    cat, _=archives()[8]
    rows=latest(HERE/"prefix-191.jsonl")
    root_ids=[k for k,r in rows.items() if r["status"]=="open"]
    snap=sorted(k for k,r in rows.items() if r["status"]=="excluded")
    extra=read(HERE/"patterns191.json")["bridges"]
    out=HERE/"prefix-branches.jsonl"
    known=latest(out)
    pack=ProofVolumes(HERE/"prefix-branches-proofs.zip")
    queue=deque()
    for root in root_ids:
        for token,p,st in branches(cat[root]["path"],(False,False)):
            queue.append((root,(token,),p,st))
    jobs=0
    with TemporaryDirectory() as tmp,out.open("a",encoding="utf8") as log:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        while queue and jobs<args.max_jobs:
            root,trace,p,st=queue.popleft()
            key=index(root,trace)
            row=known.get(key)
            if row is None:
                b=cat[root]["examples"][0]["bridge"]
                job=dict(id=key,root=root,trace=trace,stops=st,bridge=b,target=191,dimension=9,
                         path=p,blocks=[(0,len(p)-1)],certified_prefixes=snap)
                pins=set(p)
                if all(st):
                    row={k:v for k,v in job.items() if k!="path"}|dict(status="capacity",edge_upper=len(p)-1)
                else:
                    poss,faces,bounds=source_geometry(p,st)
                    masks=set(forbidden(b,tuple(snap)))|{frozenset(t["left"]+t["right"]) for t in extra[str(b)]["minimal"]}
                    job.update(bounds)
                    overlap=next((m for m in sorted(masks,key=lambda s:(len(s),sorted(s))) if m<=pins),None)
                    if overlap is not None:
                        row={k:v for k,v in job.items() if k!="path"}|dict(status="forbidden",mask=sorted(overlap))
                    elif bounds["edge_upper"] < 191:
                        row={k:v for k,v in job.items() if k!="path"}|dict(status="capacity")
                    else:
                        f,x=face_partition.formula(p,poss,faces,191)
                        additions=sorted({tuple(-x[v] for v in sorted(m-pins)) for m in masks if m<=poss})
                        f.clauses.extend(map(list,additions))
                        with patch.object(closure.degree_model,"formula",return_value=(f,x)):
                            row=closure.decision(job,args.seconds,work,tools,pack)
                known[key]=row
                print(json.dumps(row,separators=(",",":")),file=log,flush=True)
                jobs+=1
                print(b,root[-9:],"/".join(trace),row["status"],flush=True)
            if row["status"]=="witness":
                closure.cube.verify(row["path"])
                return
            if row["status"]=="open" and len(trace)<args.depth:
                for token,q,states in branches(p,st):
                    queue.append((root,trace+(token,),q,states))


if __name__=="__main__":main()
