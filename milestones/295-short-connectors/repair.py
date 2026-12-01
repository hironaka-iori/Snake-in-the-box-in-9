"""Repair the unique extra adjacency introduced by switching the one-vertex bridge."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import json
import sys
from tail_partition import HERE, closure, ProofVolumes, allowed_and_bound, parent

def changed_parent():
    p,lo,hi=parent()
    assert p[95]==48 and {p[94],p[96]}=={304,49} and 305 not in p
    q=p[:]
    q[95]=305
    assert [(i,j) for j in range(len(q)) for i in range(j-1)
            if (q[i]^q[j]).bit_count()<2]==[(20,95)]
    return q,lo,hi

def run(seconds):
    q,lo,hi=changed_parent()
    model=closure.degree_model
    base=model.formula
    def formula(path,pins,dim,target):
        f,x=base(path,pins,dim,target)
        f.at_most(list(x.values()),target+1-len(pins))
        return f,x
    out=HERE/"repair.jsonl"
    prior={r["id"]:r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    pack=ProofVolumes(HERE/"repair-proofs.zip")
    with TemporaryDirectory() as tmp:
        work=Path(tmp);tools=closure.cube.rebuild.masks.compilers(work)
        for a,b in [(21,190),(21,hi),(40,hi),(65,hi),(lo,hi)]:
            p=q[a:b+1]
            closure.cube.verify(p)
            possible,upper=allowed_and_bound(p,False)
            # For long cores find the optimum to within the available time.
            # For the shorter cores attempt the 192- and 191-edge targets.
            lowest=len(p)-1 if a<=40 else 190
            for target in range(192,lowest,-1):
                key=f"{a}-{b}-{target}"
                if prior.get(key,{}).get("status")=="witness":
                    break
                if prior.get(key,{}).get("status") in ("excluded","capacity"):
                    continue
                job=dict(id=key,path=p,dimension=9,blocks=[(0,len(p)-1)],target=target,interval=[a,b])
                if upper<target:
                    r=dict(id=key,interval=[a,b],target=target,status="capacity",edge_upper=upper)
                else:
                    with patch.object(model,"possibilities",return_value=possible),patch.object(model,"formula",formula):
                        r=closure.decision(job,seconds,work,tools,pack)
                with out.open("a",encoding="utf8") as f:
                    f.write(json.dumps(r,separators=(",",":"))+"\n")
                if r["status"]=="witness":
                    closure.cube.verify(r["path"])
                    print(key,r["status"],flush=True)
                    if target>=192: return
                    break
                # Leave lower targets on this core for an explicit follow-up if time-limited.
                if r["status"]=="open" and a>=65 and target<=191: break
            print(a,b,flush=True)

if __name__=="__main__": run(float(sys.argv[1]))
