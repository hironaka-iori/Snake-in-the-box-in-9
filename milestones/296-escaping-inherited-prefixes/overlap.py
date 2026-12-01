"""Regrow both tails while bounding how many vertices of donor 190-153 are omitted."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch
from escape import HERE, bridges, forbidden, latest, closure, ProofVolumes, allowed_and_bound
from bridge import parent

def reference():
    p,a,b=parent()
    assert len(p)==191 and set(p[a:b+1])==set(bridges()[48])
    return set(p)

def formula(p,possible,target,loss,ref,b,snap):
    pins=set(p)
    missing=ref-possible
    with patch.object(closure.degree_model,"possibilities",return_value=possible):
        f,x=closure.degree_model.formula(p,pins,9,target)
    f.at_most([-x[v] for v in sorted(ref&set(x))],loss-len(missing))
    clauses={tuple(-x[v] for v in sorted(m-pins)) for m in forbidden(b,snap) if m<=possible}
    f.clauses.extend(list(c) for c in sorted(clauses))
    return f,x

def run(target,seconds,limits):
    snap=sorted(k for k,r in latest(HERE/"prefix-191.jsonl").items() if r["status"]=="excluded")
    ref=reference()
    out=HERE/f"donor-loss-{target}.jsonl"
    old=latest(out)
    volume=ProofVolumes(HERE/f"donor-loss-{target}-proofs.zip")
    with TemporaryDirectory() as tmp:
        work=Path(tmp);tools=closure.cube.rebuild.masks.compilers(work)
        for loss in limits:
            for b,p in bridges().items():
                key=f"{b}-{loss}"
                if old.get(key,{}).get("status") in ("excluded","witness","unavailable"):continue
                possible,bound=allowed_and_bound(p,False)
                miss=sorted(ref-possible)
                job=dict(id=key,bridge=b,target=target,dimension=9,path=p,blocks=[(0,len(p)-1)],
                         loss=loss,unavailable=miss,certified_prefixes=snap)
                if len(miss)>loss:
                    r={k:v for k,v in job.items() if k!="path"};r["status"]="unavailable"
                else:
                    f,x=formula(p,possible,target,loss,ref,b,snap)
                    with patch.object(closure.degree_model,"formula",return_value=(f,x)):
                        r=closure.decision(job,seconds,work,tools,volume)
                if r["status"]=="witness":
                    q=r["path"];closure.cube.verify(q)
                    assert set(p)<=set(q) and len(ref-set(q))<=loss and len(q)>target
                    assert not any(m<=set(q) for m in forbidden(b,snap))
                with out.open("a",encoding="utf8") as log:
                    print(json.dumps(r,separators=(",",":")),file=log)
                print(key,r["status"],r.get("length"),flush=True)
                if r.get("length",0)>=191:return

if __name__=="__main__":
    run(int(sys.argv[1]),float(sys.argv[2]),list(map(int,sys.argv[3:])))
