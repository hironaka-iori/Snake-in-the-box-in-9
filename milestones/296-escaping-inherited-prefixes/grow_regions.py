"""Seek explicit longer snakes while keeping selected stretches of promising two-tail paths."""
import argparse
import json
import random
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from unittest.mock import patch

from escape import HERE, bridges, closure, forbidden, latest, read


def seeds(b):
    core=bridges()[b]
    sources = {"splice":read(HERE/"splice-arm.json")["bridges"][str(b)]["best"]["path"]}
    rec=read(HERE/"rebuild-gaps.json")["bridges"][str(b)]["best"]
    for k,w in rec.items():
        sources[k]=w["path"]
    for name,p in sources.items():
        for q in (p,p[::-1]):
            i=next((i for i in range(len(q)-len(core)+1) if q[i:i+len(core)]==core),None)
            if i is not None:
                yield name,q,i,i+len(core)-1
                break


def anchor_choices(path,a,b,rng):
    n=len(path)
    arms=[list(range(a-1,-1,-1)),list(range(b+1,n))]
    core=set(range(a,b+1))
    yield core|{j for arm in arms for j in arm[8:-4]}, "both-distal"
    for side in (0,1):
        yield core|set(arms[side][8:-4])|set(arms[1-side][12::3]),f"one-distal-{side}"
    for size in (8,14,24):
        for shift in (0,3):
            keep=set(core)
            for arm in arms:
                for i in range(7+shift,len(arm)-2,2*size):
                    keep.update(arm[i:i+size])
            yield keep,f"blocks-{size}-{shift}"
    for k in range(8):
        keep=set(core)
        for arm in arms:
            for i in range(0,len(arm),7):
                if rng.random()<0.56:
                    span=rng.randrange(3,8)
                    keep.update(arm[i:i+span])
        yield keep,f"sample-{k}"


def seek(q,pins,target,masks,seconds,work,seed):
    cube = closure.cube
    model=closure.degree_model
    possible=model.possibilities(9,pins)
    if not pins<=possible or len(possible)<target+1 or any(m<=pins for m in masks):
        return "incompatible",None
    with patch.object(model,"possibilities",return_value=possible):
        f,x=model.formula(q,pins,9,target)
    f.at_most(list(x.values()),target+1-len(pins))
    if target%2:
        for side in range(2):
            needed=(target+1)//2-sum(v.bit_count()%2==side for v in pins)
            lits=[j for v,j in x.items() if v.bit_count()%2==side]
            if needed>len(lits) or needed<0:return "incompatible",None
            f.at_most(lits,needed)
            f.at_most([-j for j in lits],len(lits)-needed)
    for m in masks:
        if m<=possible:f.clauses.append([-x[v] for v in sorted(m-pins)])
    until=monotonic()+seconds
    while True:
        file=work/"grow.cnf"
        f.save(file)
        try:
            res=subprocess.run([str(cube.G.SOLVER),"-q",f"--seed={seed}",str(file)],
                               timeout=max(0,until-monotonic()),capture_output=True)
        except subprocess.TimeoutExpired:
            return "open",None
        if res.returncode==20:return "solver-unsat",None
        assert res.returncode==10,res.stderr
        truth={int(y) for l in res.stdout.splitlines() if l.startswith(b"v ") for y in l.split()[1:]}
        vs=pins|{v for v,j in x.items() if j in truth}
        for part in cube.parts(vs):
            if len(part)==target+1:
                witness=cube.order(part)
                cube.verify(witness)
                assert pins<=set(witness) and all(not m<=set(witness) for m in masks)
                return "witness",witness
            if all(len(set(part)&set(cube.NEAR[v]))==2 for v in part):
                f.clauses.append(cube.cycle_clause(part,pins,x))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--targets",default="185,188,191,192")
    ap.add_argument("--seconds",type=float,default=1)
    ap.add_argument("--variant",choices=["191","192"],default="192")
    ap.add_argument("--output",default="regions.jsonl")
    args=ap.parse_args()
    dest=HERE/args.output
    old=latest(dest)
    snap=sorted(k for k,r in latest(HERE/"prefix-191.jsonl").items() if r["status"]=="excluded")
    transfers=read(HERE/("patterns"+args.variant+".json"))
    with TemporaryDirectory() as tmp,dest.open("a",encoding="utf8") as f:
        for t in map(int,args.targets.split(",")):
            for b in (305,48):
                masks=set(forbidden(b,tuple(snap)))|{frozenset(s["left"]+s["right"]) for s in transfers["bridges"][str(b)]["minimal"]}
                saved=set()
                for name,q,a,z in seeds(b):
                    best=0
                    for k,(indices,design) in enumerate(anchor_choices(q,a,z,random.Random(296+b))):
                        pins=frozenset(q[i] for i in indices)
                        key=f"{t}-{b}-{name}-{design}"
                        if pins in saved or len(pins)>t+1 or key in old:continue
                        saved.add(pins)
                        status,p=seek(q,pins,t,masks,args.seconds,Path(tmp),1+k)
                        row=dict(id=key,target=t,bridge=b,source=name,indices=sorted(indices),tier=args.variant,
                                 prefix_snapshot=snap,status=status)
                        if p:row["path"]=p;best=t
                        print(json.dumps(row,separators=(",",":")),file=f,flush=True)
                        if p:
                            print("witness",key,len(p)-1,flush=True)
                            if t>=192:return
                            break
                    print(t,b,name,best,flush=True)


if __name__=="__main__":main()
