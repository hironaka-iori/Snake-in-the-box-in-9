"""Reconstruct both chord windows and both ends of 192-edge one-chord walks."""
import argparse
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
PREVIOUS=HERE.parent.parent/"297-bridge-48"
sys.path.insert(0,str(PREVIOUS))
from patch_audit import valid
from patch_sat import capacity,short_cycles
from threshold import closure,ProofVolumes

Q=set(range(512))
NEAR=[{v^(1<<i) for i in range(9)} for v in range(512)]
SOURCE=HERE.parent/"join/extended-192-near3.json"


def inputs():
    near=json.loads(SOURCE.read_bytes())["near"]
    chosen={}
    for i,row in enumerate(near):
        p=row["path"]
        if len(p)!=193 or len(row["chords"])!=1:continue
        a,b=row["chords"][0]
        if not 0<a<b<len(p)-1:continue
        assert len(set(p))==193 and all((u^v).bit_count()==1 for u,v in zip(p,p[1:]))
        chords=[(j,k) for k in range(len(p)) for j in range(k-1) if (p[k]^p[j]).bit_count()==1]
        assert chords==[(a,b)]
        chosen[i]=(p,a,b)
    assert len(chosen)==19
    return chosen


def reduced(required):
    pins=set(required)
    possible=set(Q)
    while True:
        original=(len(pins),len(possible))
        adj={v:NEAR[v]&pins for v in possible}
        if any(len(adj[v])>2 for v in pins):return pins,set(),None
        parts=closure.cube.parts(pins)
        comp={}
        for i,group in enumerate(parts):
            if sum(len(adj[u]) for u in group)>=2*len(group):return pins,set(),None
            comp.update((v,-i-1) for v in group)
        full={v for v in pins if len(adj[v])==2}
        possible-={v for v in possible-pins if adj[v]&full or len(adj[v])>2 or
                   len({comp[w] for w in adj[v]})!=len(adj[v])}
        queue=[min(pins)]
        reached=set(queue)
        for v in queue:
            add=(NEAR[v]&possible)-reached
            queue.extend(add);reached.update(add)
        if not pins<=reached:return pins,set(),None
        possible=reached
        available={v:NEAR[v]&possible for v in possible}
        if any(not available[v] for v in pins):return pins,set(),None
        ends=[v for v in pins if len(available[v])==1]
        if len(ends)>2:return pins,set(),None
        add=set().union(*(available[v] for v in ends))
        if len(ends)==2:
            add.update(w for v in pins if len(available[v])==2 for w in available[v])
            possible-={v for v in possible-pins if len(available[v])<2}
        if not add<=possible:return pins,set(),None
        pins|=add
        if original==(len(pins),len(possible)):return pins,possible,comp


def ranges(p,a,b,profile,shift):
    first,second,trim=profile
    cleared={i for i in range(len(p)) if i<trim or i>=len(p)-trim}
    for centre,r in ((a,first),(b,second)):
        offset=shift*(r//2) if 10<=centre<len(p)-10 else 0
        cleared.update(range(max(0,centre-r+offset),min(len(p),centre+r+offset+1)))
    retained=[i for i in range(len(p)) if i not in cleared]
    groups=[]
    for i in retained:
        if groups and groups[-1][-1]==i-1:groups[-1][1]=i
        else:groups.append([i,i])
    return groups,{p[i] for i in retained}


def four_faces(free,adj):
    # Different partitions give different safe bounds. Use a fixed selection
    # of orientations to keep reconstruction fast and deterministic.
    choices=list(combinations(range(9),4))
    choices=choices[::7]+[(0,1,2,3),(4,5,6,7)]
    best=None
    for dims in choices:
        bits=sum(1<<j for j in dims)
        cells=defaultdict(list)
        for v in sorted(free):
            index=sum(((v>>j)&1)<<k for k,j in enumerate(dims))
            cells[v&~bits].append((index,v))
        packed=[]
        total=0
        for _,sites in sorted(cells.items()):
            sub=0
            contacts=[0]*16
            for index,v in sites:sub|=1<<index;contacts[index]=adj[v]
            cap=capacity(sub,contacts)
            total+=cap
            packed.append((sites,sub,contacts,cap))
        if best is None or total<best[0]:best=(total,packed)
    return best


def build(required,p,target,phase):
    pins,possible,comp=reduced(required)
    fixed=sorted(pins)
    stats=dict(required=len(required),propagated=len(pins),possible=len(possible))
    if not possible:return fixed,None,None,-1,stats
    odd=sum(v.bit_count()%2 for v in possible)
    free=possible-pins
    contacts={v:len(NEAR[v]&pins) for v in free}
    bound,boxes=four_faces(free,contacts)
    upper=min(len(pins)+bound,2*min(odd,len(possible)-odd)+1)-1
    stats["packing_maximum"]=bound
    if upper<target:return fixed,None,None,upper,stats
    with patch.object(closure.degree_model,"possibilities",return_value=possible):
        f,x=closure.degree_model.formula(fixed,pins,9,target)
    graph={i:set() for i in sorted(set(comp.values()))}
    for v in sorted(free):
        g={comp[w] for w in NEAR[v]&pins}
        graph[v]=(NEAR[v]&free)|g
        for c in g:graph[c].add(v)
    closed=short_cycles(graph)
    stats["contracted_short_cycles"]=len(closed)
    f.clauses.extend([-x[v] for v in c] for c in closed)
    losses=[]
    for sites,mask,attached,cap in boxes:
        ls=[x[v] for _,v in sites]
        counts=closure.cube.thresholds(f,ls,cap+1)
        if cap<len(ls):f.clauses.append([-counts[cap]])
        for i,v in sites:
            if cap and capacity(mask^(1<<i),attached)<cap:f.clauses.append([-counts[cap-1],x[v]])
        losses.extend(-z for z in counts[:cap])
    f.at_most(losses,len(pins)+bound-target-1)
    if phase=="donor":
        invert={x[v] for v in free&set(p)}
        f.clauses=[[-u if abs(u) in invert else u for u in clause] for clause in f.clauses]
        x={v:-u if u in invert else u for v,u in x.items()}
    return fixed,f,x,upper,stats


def run(args):
    paths=inputs()
    out=HERE/args.output
    before={}
    if out.exists():
        before={r["id"]:r for r in map(json.loads,out.read_bytes().splitlines())}
    profiles=[tuple(map(int,v.split(":"))) for v in args.profiles.split(",")]
    selected=([727]+[i for i in paths if i!=727]) if not args.case else args.case
    cases=[]
    if args.audit:
        for k,row in before.items():
            if row["case"] in selected:
                cases.append((k,row["case"],tuple(row["profile"]),row["shift"],row["target"],row["phase"]))
    else:
        for profile in profiles:
            for shift in map(int,args.shifts.split(",")):
                for i in selected:
                    k=f"{i}-{'_'.join(map(str,profile))}-{shift}-{args.target}-{args.phase}"
                    if k not in before or args.retry and before[k]["status"]=="open":
                        cases.append((k,i,profile,shift,args.target,args.phase))
    if args.count:cases=cases[:args.count]
    if args.audit:
        from audit_threshold import prior
    with TemporaryDirectory(prefix="snake298-chord-") as tmp:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        volumes=ProofVolumes(HERE/(out.stem+"-proofs.zip"))
        for k,i,profile,shift,target,phase in cases:
            p,a,b=paths[i]
            groups,required=ranges(p,a,b,profile,shift)
            pins,f,x,upper,stats=build(required,p,target,phase)
            job=dict(id=k,case=i,profile=profile,shift=shift,source_chord=[a,b],phase=phase,
                     dimension=9,target=target,source_intervals=groups,path=pins,
                     blocks=[[0,len(pins)-1]],edge_upper=upper,geometry=stats)
            if args.audit:
                r=before[k]
                assert r["edge_upper"]==upper and r["geometry"]==stats and r["source_intervals"]==groups
                if r["status"]=="capacity":assert upper<target
                else:
                    for c in r["cycles"]:
                        assert len(c)==len(set(c)) and all(len(NEAR[v]&set(c))>=2 for v in c)
                    with patch.object(prior,"HERE",HERE):
                        prior.verify_decision(r,pins,False,"at-least",work,tools[0],f,x)
            else:
                if upper<target:
                    r={k:v for k,v in job.items() if k!="path"}|dict(status="capacity")
                else:
                    with patch.object(closure.degree_model,"formula",return_value=(f,x)):
                        r=closure.decision(job,args.seconds,work,tools,volumes)
                if r["status"]=="witness":
                    q=r["path"];valid(q,9)
                    assert required<=set(q) and len(q)>target
                with out.open("a",encoding="utf8") as log:
                    print(json.dumps(r,separators=(",",":")),file=log,flush=True)
            print(k,r["status"],upper,r.get("length"),flush=True)
            if not args.audit and r["status"]=="witness" and r["length"]>=192:break
    if args.audit:
        key=sha256(out.read_bytes()).hexdigest()
        (HERE/(out.stem+"-audit.json")).write_text(json.dumps(dict(source_sha256=key,
            rechecked=[k for k,*_ in cases]),separators=(",",":"))+"\n",encoding="utf8")


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--profiles",default="2:2:2,5:7:5,9:14:9")
    ap.add_argument("--shifts",default="0")
    ap.add_argument("--target",type=int,default=192)
    ap.add_argument("--seconds",type=float,default=2)
    ap.add_argument("--case",type=int,action="append")
    ap.add_argument("--count",type=int)
    ap.add_argument("--phase",choices=["donor","standard"],default="donor")
    ap.add_argument("--retry",action="store_true")
    ap.add_argument("--audit",action="store_true")
    ap.add_argument("--output",default="chord-surgery.jsonl")
    run(ap.parse_args())
