"""Decide a collection of alternative shortest middles with one exact path formula."""
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import json
import sys
from face192 import HERE, ProofVolumes, allowed_and_bound, closure, formula, partition

@lru_cache(maxsize=512)
def allowed(path):
    return frozenset(allowed_and_bound(path,False)[0])

def build(data,keys):
    cores={k:set(data[k]["path"]) for k in keys}
    possible_sets={k:allowed(tuple(data[k]["path"])) for k in keys}
    pins=set.intersection(*cores.values())
    possible=set().union(*possible_sets.values())
    _,faces=partition(possible-pins)
    f,x=formula(sorted(pins),possible,faces)
    selectors=[f.variable() for k in keys]
    f.clauses.append(selectors)
    f.at_most(selectors,1)
    for k,s in zip(keys,selectors):
        f.clauses.extend([ -s,x[v]] for v in sorted(cores[k]-pins))
        f.clauses.extend([ -s,-x[v]] for v in sorted(possible-possible_sets[k]))
    return sorted(pins),f,x

def split(data,keys):
    incidence=defaultdict(list)
    for k in keys:
        for v in data[k]["path"]:
            incidence[v].append(k)
    v=min((v for v,l in incidence.items() if len(l)<len(keys)),
          key=lambda v:(abs(len(keys)-2*len(incidence[v])),v))
    left=set(incidence[v])
    return sorted(left),sorted(set(keys)-left)

def run(seconds,minimum,max_jobs):
    catalogue=json.loads((HERE/"connectors.json").read_bytes())
    data=catalogue["classes"]
    by_pair=defaultdict(list)
    for k,r in data.items():
        for occurrence in r["occurrences"]:
            by_pair[occurrence["pair"]].append(k)
    out=HERE/"groups.jsonl"
    old={r["id"]:r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    pack=ProofVolumes(HERE/"group-proofs.zip")
    # Breadth first so each orientation is attempted before subdividing.
    queue=[(name,sorted(ks)) for name,ks in by_pair.items()]
    attempts=0
    with TemporaryDirectory() as tmp:
        work=Path(tmp);tools=closure.cube.rebuild.masks.compilers(work)
        for group,keys in queue:
            prior=old.get(group)
            if prior and prior["keys"]!=keys:
                raise ValueError("Saved group has different members")
            if not prior:
                if attempts>=max_jobs: break
                pins,f,x=build(data,keys)
                job=dict(id=group,keys=keys,path=pins,dimension=9,target=192,blocks=[(0,len(pins)-1)])
                with patch.object(closure.degree_model,"formula",return_value=(f,x)):
                    prior=closure.decision(job,seconds,work,tools,pack)
                with out.open("a",encoding="utf8") as file:
                    print(json.dumps(prior,separators=(",",":")),file=file)
                attempts+=1
                print(group,len(keys),prior["status"],flush=True)
            if prior["status"]=="witness":
                q=prior["path"]
                assert len(q)==193 and any(set(data[k]["path"])<=set(q) for k in keys)
                closure.cube.verify(q)
                return
            if prior["status"]=="open" and len(keys)>minimum:
                a,b=split(data,keys)
                queue.extend([(group+".0",a),(group+".1",b)])

if __name__=="__main__":
    run(float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
