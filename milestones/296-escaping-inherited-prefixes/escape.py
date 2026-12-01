"""Search the two single-vertex bridges after excluding certified donor prefixes."""
from pathlib import Path
from functools import lru_cache
from tempfile import TemporaryDirectory
from unittest.mock import patch
import json
import sys

HERE=Path(__file__).resolve().parent
PREV=HERE.parent/"295-short-connectors"
sys.path.insert(0,str(PREV))
import face192
import face_partition
from tail_partition import ProofVolumes, allowed_and_bound, closure

def read(path):
    return json.loads(path.read_bytes())

def latest(path):
    if not path.exists():
        return {}
    return {r["id"]:r for r in map(json.loads,path.read_bytes().splitlines())}

@lru_cache(maxsize=1)
def bridges():
    data=read(PREV/"connectors.json")["classes"]
    return {v["occurrences"][0]["interior"][0]:v["path"] for v in data.values() if len(v["path"])==81}

@lru_cache(maxsize=1)
def archives():
    return {n:(read(PREV/f"prefix{n}.json"),latest(PREV/f"prefix{n}-at191.jsonl")) for n in (8,16)}

def forbidden(bridge,snapshot=()):
    # Every example is in the labelled coordinates of the designated bridge.
    seeds=set(snapshot)
    masks=set()
    for n,(catalogue,decisions) in archives().items():
        for key,r in catalogue.items():
            if key not in seeds and decisions[key]["status"] not in ("excluded","capacity"):
                continue
            for e in r["examples"]:
                if e["bridge"]==bridge:
                    masks.add(frozenset(e["tail"]))
    return sorted((m for m in masks if len(m)==8 or not any(len(t)<len(m) and t<=m for t in masks)),
                  key=lambda m:(len(m),sorted(m)))

def build(p,bridge,target,snapshot):
    possible,bound=allowed_and_bound(p,False)
    pins=set(p)
    cap,faces=face_partition.partition(possible-pins)
    upper=min(bound,len(p)-1+cap)
    if target==192:
        f,x=face192.formula(p,possible,faces)
    elif target==191:
        f,x=face_partition.formula(p,possible,faces,191)
    else:
        with patch.object(closure.degree_model,"possibilities",return_value=possible):
            f,x=closure.degree_model.formula(p,pins,9,target)
        f.at_most(list(x.values()),target+1-len(p))
        for full,bits,limit in faces:
            lits=[x[full[i]] for i in face_partition.positions(bits)]
            if len(lits)>limit:
                f.at_most(lits,limit)
    applied=set()
    for mask in forbidden(bridge,snapshot):
        if mask<=possible:
            c=tuple(-x[v] for v in sorted(mask-pins))
            applied.add(c)
    f.clauses.extend(list(c) for c in sorted(applied))
    return f,x,upper,len(applied)

def jobs(mode):
    if mode=="roots":
        for b,p in bridges().items():
            yield str(b),b,p
    elif mode=="prefix":
        cat,decisions=archives()[8]
        for key,r in cat.items():
            if decisions[key]["status"]=="open":
                # The first example supplies the stored representative.
                yield key,r["examples"][0]["bridge"],r["path"]
    else:
        raise ValueError(mode)

def run(mode,target,seconds):
    out=HERE/f"{mode}-{target}.jsonl"
    old=latest(out)
    pack=ProofVolumes(HERE/f"{mode}-{target}-proofs.zip")
    snap=sorted(k for k,r in latest(HERE/"prefix-191.jsonl").items() if r["status"]=="excluded") if mode=="roots" or "--learn" in sys.argv[4:] else []
    with TemporaryDirectory() as tmp:
        work=Path(tmp);tools=closure.cube.rebuild.masks.compilers(work)
        for k,b,p in jobs(mode):
            if k in old and old[k]["status"] in ("excluded","witness"):
                continue
            f,x,upper,ncuts=build(p,b,target,snap)
            job=dict(id=k,bridge=b,dimension=9,target=target,path=p,blocks=[(0,len(p)-1)],
                     certified_prefixes=snap,active_clauses=ncuts,edge_upper=upper)
            with patch.object(closure.degree_model,"formula",return_value=(f,x)):
                row=closure.decision(job,seconds,work,tools,pack)
            if row["status"]=="witness":
                q=row["path"]
                closure.cube.verify(q)
                assert len(q)==target+1 and set(p)<=set(q)
                assert not any(m<=set(q) for m in forbidden(b,snap))
            with out.open("a",encoding="utf8") as file:
                print(json.dumps(row,separators=(",",":")),file=file)
            print(k[:15],b,ncuts,row["status"],flush=True)
            if row["status"]=="witness" and target>=191:
                break

if __name__=="__main__":
    run(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]))
