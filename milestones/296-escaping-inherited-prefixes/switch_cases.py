"""Decide length thresholds for the sole obstruction to switching from 305 to 48."""
from functools import lru_cache
from itertools import combinations
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from escape import HERE, ProofVolumes, allowed_and_bound, bridges, closure, face_partition as face, forbidden, latest, read


@lru_cache(maxsize=65536)
def pinned_cap(bits, pins):
    if not pins:
        return face.forest_cap(bits)
    for i in face.positions(bits):
        adjacent=face.NEAR4[i]&bits
        if adjacent.bit_count()>2:
            claw=(1<<i)|sum(1<<j for j in list(face.positions(adjacent))[:3])
            return max((pinned_cap(bits^(1<<j),pins) for j in face.positions(claw&~pins)),default=-1000)
    left=bits
    cap=bits.bit_count()
    while left:
        component=left&-left
        fringe=component
        while fringe:
            j=(fringe&-fringe).bit_length()-1
            fringe &= fringe-1
            fresh=face.NEAR4[j]&bits&~component
            component|=fresh
            fringe|=fresh
        left &= ~component
        if all((face.NEAR4[j]&bits).bit_count()==2 for j in face.positions(component)):
            if not component&~pins:return -1000
            cap-=1
    return cap


def partition(possible,pins):
    split={}
    @lru_cache(maxsize=None)
    def best(base,free):
        if free.bit_count()==4:
            vs=face.face_vertices(base,free)
            bits=sum(1<<j for j,v in enumerate(vs) if v in possible)
            fixed=sum(1<<j for j,v in enumerate(vs) if v in pins)
            return pinned_cap(bits,fixed)-fixed.bit_count()
        cap,bit=min((best(base,free^(1<<i))+best(base^(1<<i),free^(1<<i)),1<<i)
                    for i in face.positions(free))
        split[base,free]=bit
        return cap
    cap=best(0,511)
    def walk(base,free):
        if free.bit_count()==4:
            vs=face.face_vertices(base,free)
            bits=sum(1<<j for j,v in enumerate(vs) if v in possible)
            fixed=sum(1<<j for j,v in enumerate(vs) if v in pins)
            yield vs,bits,fixed,pinned_cap(bits,fixed)-fixed.bit_count()
        else:
            bit=split[base,free]
            yield from walk(base,free^bit)
            yield from walk(base^bit,free^bit)
    return cap,list(walk(0,511))


def decide(b, neighbours, target, seconds, snap, work, tools, pack, step=None, onward=None):
    core=bridges()[b]
    extras=[56,*neighbours]
    if step is not None and step>=0:extras.append(step)
    if onward is not None and onward>=0:extras.append(onward)
    sequence=core+extras
    pins=set(sequence)
    blocked={40,58}-set(neighbours)
    if step is not None:
        blocked|=set(closure.cube.NEAR[40])-{56,step}
    if onward is not None:
        blocked|=set(closure.cube.NEAR[8])-{40,onward}
    possible0,_=allowed_and_bound(core,False)
    k=f"{b}-{'-'.join(map(str,neighbours))}-{target}"+("" if step is None else f"-step{step}")+("" if onward is None else f"-next{onward}")
    job=dict(id=k,path=sequence,blocks=[(0,len(core)-1),*( (i,i) for i in range(len(core),len(sequence)))],
             dimension=9,bridge=b,target=target,neighbours=neighbours,certified_prefixes=snap)
    if step is not None:
        job.update(step=step)
        if onward is not None:
            job.update(onward=onward)
            if onward==-1 and len(neighbours)==1:
                return {k:v for k,v in job.items() if k!="path"}|dict(status="sealed-arm")
        if step==-1 and len(neighbours)==1 or step==42 and len(neighbours)==2:
            return {k:v for k,v in job.items() if k!="path"}|dict(status="sealed-pair" if step==-1 else "square")
    possible=(possible0&closure.degree_model.possibilities(9,pins))-blocked
    cap,faces=partition(possible,pins)
    job["edge_upper"]=len(pins)+cap-1
    if job["edge_upper"]<target:
        return {k:v for k,v in job.items() if k!="path"}|dict(status="capacity")
    with patch.object(closure.degree_model,"possibilities",return_value=possible):
        f,x=closure.degree_model.formula(sequence,pins,9,target)
    if step is not None:
        for cycle in face.small_cycles(9,possible):
            f.clauses.append([-x[v] for v in sorted(cycle) if v in x])
    if target>=191:
        maskset=set(forbidden(b,tuple(snap)))|{frozenset(t["left"]+t["right"])
            for t in read(HERE/f"patterns{min(target,192)}.json")["bridges"][str(b)]["minimal"]}
        f.clauses.extend(map(list,sorted({tuple(-x[v] for v in sorted(m-pins)) for m in maskset if m<=possible})))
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
    with patch.object(closure.degree_model,"formula",return_value=(f,x)):
        result=closure.decision(job,seconds,work,tools,pack)
    if result["status"]=="witness":
        p=result["path"]
        closure.cube.verify(p)
        assert pins<=set(p) and not blocked&set(p) and len(p)>target
    return result


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--targets",default="191,192,188,185,180")
    ap.add_argument("--seconds",type=float,default=6)
    ap.add_argument("--split40",action="store_true")
    ap.add_argument("--split8",action="store_true")
    args=ap.parse_args()
    snap=sorted(k for k,r in latest(HERE/"prefix-191.jsonl").items() if r["status"]=="excluded")
    split=args.split40 or args.split8
    out=HERE/("switch-step8.jsonl" if args.split8 else "switch-step40.jsonl" if split else "switch-cases.jsonl")
    old=latest(out)
    with TemporaryDirectory() as tmp,out.open("a",encoding="utf8") as file:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        pack=ProofVolumes(HERE/("switch-step8-proofs.zip" if args.split8 else "switch-step40-proofs.zip" if split else "switch-proofs.zip"))
        for t in map(int,args.targets.split(",")):
            for nn in (((40,),(40,58)) if split else ((40,),(58,),(40,58))):
                choices=([(8,x) for x in (-1,0,12,264)] if args.split8 else
                         [(s,None) for s in (-1,8,41,42,296)] if split else [(None,None)])
                for step,onward in choices:
                    key=f"305-{'-'.join(map(str,nn))}-{t}"+("" if step is None else f"-step{step}")+("" if onward is None else f"-next{onward}")
                    if old.get(key,{}).get("status") in ("excluded","capacity","witness","sealed-pair","sealed-arm","square"):continue
                    r=decide(305,nn,t,args.seconds,snap,work,tools,pack,step,onward)
                    print(json.dumps(r,separators=(",",":")),file=file,flush=True)
                    print(t,nn,step,r.get("edge_upper"),r["status"],r.get("length"),flush=True)


if __name__=="__main__":main()
