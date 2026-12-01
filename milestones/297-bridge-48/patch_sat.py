"""Reconstruct an arbitrary subcube patch after contracting its fixed exterior paths."""
import argparse
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from patch_audit import HERE,bank,earlier,valid
from threshold import ProofVolumes,closure


def geometry(p,dim,axes,face):
    mask=sum(1<<a for a in axes)
    value=sum(1<<a for j,a in enumerate(axes) if face>>j&1)
    mutable={v for v in range(1<<dim) if v&mask==value}
    runs=[]
    for v in p:
        if v in mutable:continue
        if not runs or (runs[-1][-1]^v).bit_count()!=1:runs.append([])
        runs[-1].append(v)
    outside={v for r in runs for v in r}
    assert outside==set(p)-mutable
    tags={v:-i-1 for i,r in enumerate(runs) for v in r}
    interior={v for r in runs for v in r[1:-1]}
    graph={-i-1:set() for i in range(len(runs))}
    attached={}
    for v in sorted(mutable):
        touched={v^(1<<i) for i in range(dim)} & outside
        ends={tags[w] for w in touched}
        if len(ends)!=len(touched) or touched&interior:continue
        attached[v]=len(touched)
        graph[v]=set(ends)
        for a in ends:graph[a].add(v)
    for v in attached:
        graph[v].update(v^(1<<i) for i in range(dim) if v^(1<<i) in attached)
    return sorted(outside),runs,graph,attached


def short_cycles(graph):
    result=set()
    for u in sorted(graph):
        for v,w in combinations(sorted(graph[u]),2):
            if v in graph[w]:
                result.add(tuple(sorted(x for x in (u,v,w) if x>=0)))
            for z in (graph[v]&graph[w])-{u}:
                result.add(tuple(sorted(x for x in (u,v,w,z) if x>=0)))
    return sorted(result)


N4=[sum(1<<(v^(1<<j)) for j in range(4)) for v in range(16)]


def capacity(mask,attached):
    @lru_cache(maxsize=None)
    def cap(s):
        for v in range(16):
            if not (s>>v&1):continue
            adjacent=N4[v]&s
            limit=2-attached[v]
            if adjacent.bit_count()>limit:
                conflict=[v]
                for j in range(limit+1):
                    bit=adjacent&-adjacent;adjacent-=bit
                    conflict.append(bit.bit_length()-1)
                return max(cap(s^(1<<w)) for w in conflict)
        # A maximum-degree-two graph is a disjoint union of paths and cycles.
        left=s
        total=s.bit_count()
        while left:
            todo=left&-left;left^=todo
            cycle=True
            while todo:
                b=todo&-todo;todo^=b
                adj=N4[b.bit_length()-1]&s
                cycle=cycle and adj.bit_count()==2
                new=adj&left;left^=new;todo|=new
            total-=int(cycle)
        return total
    out=cap(mask)
    cap.cache_clear()
    return out


def partition(attached,dim,axes):
    free=[j for j in range(dim) if j not in axes]
    best=None
    for directions in combinations(free,4):
        m=sum(1<<j for j in directions)
        blocks=defaultdict(list)
        for v,a in attached.items():
            i=sum(((v>>j)&1)<<k for k,j in enumerate(directions))
            blocks[v&~m].append((i,v,a))
        cost=0
        packed=[]
        for base,entries in sorted(blocks.items()):
            limits=[0]*16
            bits=0
            for i,v,a in entries:limits[i]=a;bits|=1<<i
            bound=capacity(bits,limits)
            cost+=bound
            packed.append((bits,limits,sorted(entries),bound))
        if best is None or cost<best[0]:best=(cost,directions,packed)
    return best


def model(p,d,axes,face,target,verify_local=False):
    outside,runs,graph,attached=geometry(p,d,axes,face)
    f=closure.cube.G.Formula()
    x={v:f.variable() for v in sorted(attached)}
    ends=[]
    for v,near in sorted(graph.items()):
        mandatory=v<0
        fixed=0 if mandatory else attached[v]
        enabled=[] if mandatory else [-x[v]]
        ns=[x[w] for w in sorted(near) if w>=0]
        for group in combinations(ns,3-fixed):
            f.clauses.append(enabled+[-u for u in group])
        if fixed==2:continue
        endpoint=f.variable();ends.append(endpoint)
        if not mandatory:f.clauses.append([-endpoint,x[v]])
        for group in combinations(ns,2-fixed):
            f.clauses.append([-endpoint]+[-u for u in group])
        if fixed==1:
            f.clauses.append(enabled+[endpoint]+ns)
        else:
            f.clauses.append(enabled+ns)
            for i,u in enumerate(ns):
                f.clauses.append(enabled+[endpoint,-u]+ns[:i]+ns[i+1:])
    ranks=closure.cube.thresholds(f,ends,3)
    f.clauses.append(ranks[1:2])
    if len(ranks)==3:f.clauses.append([-ranks[2]])
    cycles=short_cycles(graph)
    for c in cycles:
        f.clauses.append([-x[v] for v in c])
        if verify_local:
            chosen=set(outside)|set(c)
            assert any(sum(len({u^(1<<i) for i in range(d)}&set(part)) for u in part)>=2*len(part)
                       for part in closure.cube.parts(chosen))
    for colour in (0,1):
        ns=[-x[v] for v in x if v.bit_count()%2==colour]
        fixed=sum(v.bit_count()%2==colour for v in outside)
        f.at_most(ns,len(ns)+fixed-(target+1)//2)
    bound,directions,blocks=partition(attached,d,axes)
    deficit=[]
    for mask,limits,items,cap in blocks:
        values=[x[v] for i,v,a in items]
        counts=closure.cube.thresholds(f,values,cap+1)
        if cap<len(values):f.clauses.append([-counts[cap]])
        critical=set()
        for i,v,a in items:
            if cap and capacity(mask^(1<<i),limits)<cap:
                f.clauses.append([-counts[cap-1],x[v]])
                critical.add(v)
        deficit.extend(-lit for lit in counts[:cap])
        if verify_local:
            # Any larger valid set contains a valid set of size cap+1.
            # A valid cap-set omitting a critical vertex would refute its implication.
            vertices=[v for _,v,_ in items]
            for size in (cap+1,cap):
                if size==cap and not critical:continue
                for subset in combinations(vertices,size):
                    s=set(subset)
                    if size==cap and critical<=s:continue
                    deg={v:[w for w in s if (v^w).bit_count()==1] for v in s}
                    if any(len(deg[v])+attached[v]>2 for v in s):continue
                    assert any(all(len(deg[v])==2 for v in part) for part in closure.cube.parts(s))
    f.at_most(deficit,bound-(target+1-len(outside)))
    stats=dict(outside_vertices=len(outside),outside_components=len(runs),viable_sites=len(x),
               short_cycle_clauses=len(cycles),packing_bound=bound,packing_axes=list(directions))
    return f,x,outside,runs,stats


def rows_at(path):
    if path.exists():
        with path.open("rb") as f:
            for line in f:yield json.loads(line)


def jobs(args,donors):
    pending={}
    ledger=HERE/f"patches-{args.group}-c{args.codim}.jsonl"
    for r in rows_at(ledger):
        if r["target"]!=args.target:continue
        if r["status"]=="open" or args.case and r["id"] in args.case:
            pending[r["id"]]=r
        else:pending.pop(r["id"],None)
    previous=earlier(args.group,args.target)
    for k,r in sorted(pending.items(),key=lambda p:(int(p[1]["donor"].split("-")[1]),p[1]["axes"],p[1]["face"])):
        if args.case and k not in args.case:continue
        if args.donor and r["donor"] not in args.donor:continue
        if not args.case and not args.include_face_covered and any((r["donor"],a,1-((r["face"]>>j)&1)) in previous
                                                for j,a in enumerate(r["axes"])):continue
        yield k,r


def main(args):
    donors=bank(args.group)
    out=HERE/f"patch-sat-{args.group}-c{args.codim}.jsonl"
    old={r["id"]:r for r in rows_at(out) if r["target"]==args.target}
    from audit_threshold import prior
    with TemporaryDirectory(prefix="snake297-patch-sat-") as tmp:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        pack=ProofVolumes(HERE/f"patch-sat-{args.group}-c{args.codim}-proofs.zip")
        if args.audit:
            cases=[(k,r) for k,r in old.items() if (not args.case or k in args.case)
                   and (not args.donor or r["donor"] in args.donor)]
        else:
            cases=[(k,r) for k,r in jobs(args,donors) if k not in old or (args.retry and old[k]["status"]=="open")]
        cases=cases[args.start:None if args.count is None else args.start+args.count]
        audited={}
        for k,item in cases:
            d,p=donors[item["donor"]]
            axes,face=item["axes"],item["face"]
            f,x,outside,runs,stats=model(p,d,axes,face,args.target,args.audit)
            if args.audit:
                r=item
                assert r["model"]==stats
                if not r.get("outside_only"):
                    for c in r["cycles"]:
                        nodes=set(c)
                        assert len(nodes)==len(c) and all(sum((v^(1<<i)) in nodes for i in range(d))==2 for v in c)
                    with patch.object(prior,"HERE",HERE):
                        prior.verify_decision(r,outside,False,"at-least",work,tools[0],f,x)
            else:
                job=dict(id=k,donor=item["donor"],dimension=d,axes=axes,face=face,target=args.target,
                         path=outside,blocks=[[0,len(outside)-1]],model=stats)
                if len(runs)==1 and len(runs[0])>args.target:
                    r={k:v for k,v in job.items() if k!="path"}
                    r.update(status="witness",outside_only=True,path=runs[0],length=len(runs[0])-1)
                else:
                    with patch.object(closure.degree_model,"formula",return_value=(f,x)):
                        r=closure.decision(job,args.seconds,work,tools,pack)
            if r["status"]=="witness":
                q=r["path"];valid(q,d)
                change=set(q)^set(p)
                assert len(q)>args.target and all(all((v>>a)&1==(face>>j)&1 for j,a in enumerate(axes)) for v in change)
            if args.audit:
                audited[k]=r["status"]
            else:
                with out.open("a",encoding="utf8") as record:
                    print(json.dumps(r,separators=(",",":")),file=record,flush=True)
            print(k,r["status"],stats["viable_sites"],stats["packing_bound"],flush=True)
            if not args.audit and r["status"]=="witness" and d==9:break
        if args.audit:
            file=HERE/(args.output or f"patch-sat-{args.group}-c{args.codim}-audit.json")
            file.write_text(json.dumps(dict(cases=audited,statuses=dict(Counter(audited.values()))),
                                       separators=(",",":"))+"\n",encoding="utf8")


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("group",choices=["archive","controls"])
    ap.add_argument("--codim",type=int,default=2)
    ap.add_argument("--target",type=int)
    ap.add_argument("--seconds",type=float,default=4)
    ap.add_argument("--case",action="append")
    ap.add_argument("--donor",action="append")
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--count",type=int)
    ap.add_argument("--include-face-covered",action="store_true")
    ap.add_argument("--retry",action="store_true")
    ap.add_argument("--audit",action="store_true")
    ap.add_argument("--output")
    args=ap.parse_args()
    if args.target is None:args.target=192 if args.group=="archive" else 98
    if args.count is None and not args.audit:args.count=12
    main(args)
