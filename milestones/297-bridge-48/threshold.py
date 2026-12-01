"""Decide unrestricted completions of the two tails through the fixed bridge 48."""
import argparse
from collections import deque
from functools import lru_cache
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
PREV=HERE.parent/"296-escaping-inherited-prefixes"
sys.path.insert(0,str(PREV))
from switch_cases import partition,pinned_cap
from escape import bridges,allowed_and_bound,closure,face_partition as face,forbidden,latest,read,ProofVolumes
from endpoint192 import branches


@lru_cache(maxsize=2)
def masks(tier):
    snap=tuple(sorted(k for k,r in latest(PREV/"prefix-191.jsonl").items() if r["status"]=="excluded"))
    return set(forbidden(48,snap))|{frozenset(p["left"]+p["right"]) for p in
        read(PREV/f"patterns{tier}.json")["bridges"]["48"]["minimal"]}


def geometry(p,stops):
    q=p[::-1] if stops==(True,False) else p
    possible,reach=allowed_and_bound(q,any(stops))
    cap,faces=partition(possible,set(p))
    return possible,faces,min(reach,len(p)-1+cap)


def formula(p,possible,faces,target):
    pins=set(p)
    with patch.object(closure.degree_model,"possibilities",return_value=possible):
        f,x=closure.degree_model.formula(p,pins,9,target)
    for cycle in face.small_cycles(9,possible):
        f.clauses.append(closure.cube.cycle_clause(cycle,pins,x))
    if target>=191:
        extra=masks(min(192,target))
        f.clauses.extend(map(list,sorted({tuple(-x[v] for v in sorted(m-pins)) for m in extra if m<=possible})))
    deficit=[]
    for vs,bits,fixed,bound in faces:
        inds=list(face.positions(bits&~fixed))
        if not inds:continue
        lits=[x[vs[i]] for i in inds]
        counts=closure.cube.thresholds(f,lits,bound+1)
        if bound<len(lits):
            f.clauses.append([-counts[bound]])
            for i,lit in zip(inds,lits):
                without=pinned_cap(bits^(1<<i),fixed)-fixed.bit_count()
                if without<bound:f.clauses.append([-counts[without],lit])
        deficit.extend(-v for v in counts[:bound])
    f.at_most(deficit,len(deficit)-(target+1-len(pins)))
    return f,x


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--targets",default="202,198,196,194,192")
    ap.add_argument("--depth",type=int,default=0)
    ap.add_argument("--seconds",type=float,default=8)
    ap.add_argument("--retry",action="store_true")
    args=ap.parse_args()
    out=HERE/"decisions.jsonl"
    old=latest(out)
    with TemporaryDirectory() as tmp,out.open("a",encoding="utf8") as file:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        pack=ProofVolumes(HERE/"threshold-proofs.zip")
        for target in map(int,args.targets.split(",")):
            queue=deque([(bridges()[48],(False,False),())])
            while queue:
                p,st,trace=queue.popleft()
                k="/".join((str(target),*trace))
                row=old.get(k)
                if row is None or args.retry and row["status"]=="open" and len(trace)==args.depth:
                    job=dict(id=k,dimension=9,bridge=48,target=target,blocks=[[0,len(p)-1]],
                             path=p,stops=list(st),trace=list(trace))
                    if all(st):
                        job["edge_upper"]=len(p)-1
                    else:
                        poss,faces,job["edge_upper"]=geometry(p,st)
                    if job["edge_upper"]<target:
                        row={j:v for j,v in job.items() if j!="path"}|dict(status="capacity")
                    else:
                        f,x=formula(p,poss,faces,target)
                        with patch.object(closure.degree_model,"formula",return_value=(f,x)):
                            row=closure.decision(job,args.seconds,work,tools,pack)
                        if row["status"]=="witness":
                            q=row["path"];closure.cube.verify(q)
                            assert len(q)>target and set(p)<=set(q)
                    print(json.dumps(row,separators=(",",":")),file=file,flush=True)
                    print(k,row["status"],row["edge_upper"],row.get("length"),flush=True)
                    old[k]=row
                if row["status"]=="witness" and row["length"]>=192:return
                if row["status"]=="open" and len(trace)<args.depth:
                    queue.extend((q,flags,trace+(v,)) for v,q,flags in branches(p,st))


if __name__=="__main__":main()
