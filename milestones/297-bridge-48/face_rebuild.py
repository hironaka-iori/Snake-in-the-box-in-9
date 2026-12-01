"""Keep the occupied vertices of one face and reconstruct its opposite face."""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import permutations,product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from threshold import HERE,PREV,ProofVolumes,bridges,closure,face,latest,masks,read


def canonical_face(vertices,d):
    """Canonise a face subset under coordinate permutations and translations."""
    S=set(vertices)
    first=None
    anchors=[]
    for v in sorted(S):
        hist=[0]*(d+1)
        for w in S:hist[(v^w).bit_count()]+=1
        score=tuple(hist)
        if first is None or score<first:first,anchors=score,[v]
        elif score==first:anchors.append(v)
    best=None
    for v in anchors:
        points=[w^v for w in S]
        groups=defaultdict(list)
        for j in range(d):
            hist=[0]*(d+1)
            for u in points:
                if u&(1<<j):hist[u.bit_count()]+=1
            groups[tuple(hist)].append(j)
        for order in product(*(permutations(groups[k]) for k in sorted(groups))):
            axes=tuple(a for group in order for a in group)
            shape=tuple(sorted(sum(((w>>a)&1)<<j for j,a in enumerate(axes)) for w in points))
            if best is None or shape<best:best=shape
    return best


def outside_inputs():
    bank=closure.donors()
    return {k:v for k,v in bank.items() if k.startswith("191-")}


def sources(group):
    if group=="archive":return {k:(d,p,[]) for k,(d,p) in outside_inputs().items()}
    if group=="controls":
        prev=PREV.parent
        rows=read(prev/"248-rooted-arm-capacity"/"parents.json")["rows"]
        cases={f"q8-{r['donor_index']}":(8,r["path"],[]) for r in rows if r["edges"]==96}
        cases["q8-98"]=(8,read(prev/"276-partners-of-optimal-arms"/"input-arms.json")["published"]["Carlson"]["geometric_vertices"],[])
        return cases
    c=bridges()[48]
    return {k:(9,v,c) for k,v in {
        "donor190":read(PREV/"regrow.json")["bridges"]["48"]["best"]["path"],
        "escaped181":read(PREV/"rebuild-targeted.json")["bridges"]["48"]["best"]["escaped"]["path"],
        "escaped182":read(PREV/"rebuild-gaps.json")["bridges"]["48"]["best"]["escaped"]["path"]}.items()}


def catalogue(group,bank):
    table={}
    for name,(d,p,core) in bank.items():
        for axis in range(d):
            bit=1<<axis
            for side in (0,1):
                locked=[v for v in p if bool(v&bit)==bool(side)]
                proj=[(v&(bit-1))|((v>>(axis+1))<<axis) for v in locked]
                shape=canonical_face(proj,d-1) if group!="bridge" else (name,axis,side)
                table.setdefault(shape,[]).append([name,axis,side])
    return list(table.values())


def region(d,p,core,axis,side):
    bit=1<<axis
    allsites=set(range(1<<d))
    layer={v for v in allsites if bool(v&bit)==bool(side)}
    retained=set(p)&layer
    near=lambda v:set(closure.cube.NEAR[v])&allsites
    deg={v:len(near(v)&retained) for v in retained}
    assert max(deg.values())<=2
    isolated={v for v,n in deg.items() if not n}
    assert len(isolated)<=2
    ends={v for v,n in deg.items() if n==1}
    pins=retained|set(core)|{v^bit for v in isolated}
    possible=(allsites-(layer-retained))-{v^bit for v,n in deg.items() if n==2}
    while True:
        old=(len(pins),len(possible))
        if not pins<=possible:return pins,set(),ends,isolated
        nd={v:len(near(v)&pins) for v in possible}
        if any(nd[v]>2 for v in pins):return pins,set(),ends,isolated
        full={v for v in pins if nd[v]==2}
        possible-= {v for v in possible-pins if nd[v]>2 or near(v)&full}
        available={v:near(v)&possible for v in possible}
        if any(not available[v] for v in pins):return pins,set(),ends,isolated
        forced_ends=[v for v in pins if len(available[v])==1]
        if len(forced_ends)>2:return pins,set(),ends,isolated
        for v in forced_ends:pins.update(available[v])
        if len(forced_ends)==2:
            for v in list(pins):
                if len(available[v])==2:pins.update(available[v])
            possible-= {v for v in possible-pins if len(available[v])<2}
        reached={min(pins)}
        todo=list(reached)
        for v in todo:
            fresh=(near(v)&possible)-reached
            reached.update(fresh);todo.extend(fresh)
        if not pins<=reached:return pins,set(),ends,isolated
        possible=reached
        if old==(len(pins),len(possible)):break
    return pins,possible,ends,isolated


def solve(key,d,p,core,axis,side,target,seconds,work,tools,pack):
    bit=1<<axis
    pins,possible,ends,isolated=region(d,p,core,axis,side)
    n=len(possible)
    ev=sum(v.bit_count()%2==0 for v in possible)
    upper=min(n,2*min(ev,n-ev)+1)-1
    job=dict(id=key,axis=axis,side=side,dimension=d,target=target,path=sorted(pins),
             blocks=[[0,len(pins)-1]],edge_upper=upper,forced=len(pins),available=n)
    if upper<target:
        return {k:v for k,v in job.items() if k!="path"}|dict(status="capacity")
    if core and target>=191:
        hit=next((m for m in sorted(masks(min(target,192)),key=lambda s:(len(s),sorted(s))) if m<=pins),None)
        if hit is not None:
            return {k:v for k,v in job.items() if k!="path"}|dict(status="pattern",mask=sorted(hit))
    copies={v^bit for v in ends}
    budget=2-len(isolated)-len(copies-possible)
    if budget<0:
        return {k:v for k,v in job.items() if k!="path"}|dict(status="endpoints")
    forced_cycle=next((c for c in closure.cube.parts(pins) if all(len(set(closure.cube.NEAR[v])&set(c))==2 for v in c)),None)
    if forced_cycle is not None:
        return {k:v for k,v in job.items() if k!="path"}|dict(status="cycle",cycle=sorted(forced_cycle))
    with patch.object(closure.degree_model,"possibilities",return_value=possible):
        f,x=closure.degree_model.formula(job["path"],pins,d,target)
    f.at_most([-x[v] for v in sorted(copies&x.keys())],budget)
    for cycle in face.small_cycles(d,possible):
        f.clauses.append(closure.cube.cycle_clause(cycle,pins,x))
    if core and target>=191:
        f.clauses.extend(map(list,sorted({tuple(-x[v] for v in sorted(m-pins)) for m in masks(min(target,192)) if m<=possible})))
    with patch.object(closure.degree_model,"formula",return_value=(f,x)):
        r=closure.decision(job,seconds,work,tools,pack)
    if r["status"]=="witness":
        q=r["path"];closure.cube.verify(q)
        assert {v for v in p if (v>>axis)&1==side}=={v for v in q if (v>>axis)&1==side}
        assert set(core)<=set(q) and len(q)>target
    return r


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("group",choices=["archive","bridge","controls"])
    ap.add_argument("--targets",required=True)
    ap.add_argument("--seconds",type=float,default=3)
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--count",type=int)
    args=ap.parse_args()
    bank=sources(args.group)
    cf=HERE/f"faces-{args.group}.json"
    if cf.exists():groups=read(cf)
    else:
        groups=catalogue(args.group,bank)
        cf.write_text(json.dumps(groups,separators=(",",":"))+"\n",encoding="utf8")
    out=HERE/f"face-{args.group}.jsonl"
    old=latest(out)
    pack=ProofVolumes(HERE/f"face-{args.group}-proofs.zip")
    print("equivalence classes",len(groups),"labelled",sum(map(len,groups)),flush=True)
    with TemporaryDirectory() as tmp,out.open("a",encoding="utf8") as log:
        work=Path(tmp);tools=closure.cube.rebuild.masks.compilers(work)
        for t in map(int,args.targets.split(",")):
            totals=defaultdict(int)
            for i in range(args.start,min(len(groups),args.start+args.count) if args.count else len(groups)):
                name,axis,side=groups[i][0];k=f"{i}-{t}"
                if old.get(k,{}).get("status") in ("witness","excluded","capacity","pattern","endpoints","cycle"):continue
                d,p,c=bank[name]
                r=solve(k,d,p,c,axis,side,t,args.seconds,work,tools,pack)
                r.update(source=name,representative=i)
                print(json.dumps(r,separators=(",",":")),file=log,flush=True)
                totals[r["status"]]+=1
                if r["status"]=="witness" and d==9 and r["length"]>=192:
                    print("record witness",k,flush=True);return
                if (i+1)%50==0:print(i+1,dict(totals),flush=True)
            print(t,dict(totals),flush=True)


if __name__=="__main__":main()
