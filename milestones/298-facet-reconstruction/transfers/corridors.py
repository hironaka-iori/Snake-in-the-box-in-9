"""Bound facet repairs by the block-cut tree after contracting mandatory paths."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
R297 = HERE.parents[1]/"297-bridge-48"
sys.path.insert(0, str(R297))
from face_audit import propagate as fixed_face
from face_transfer import NEAR, bitset, components, propagate

EVEN = bitset(v for v in range(512) if not v.bit_count()%2)


@cache
def read(p):
    return json.loads(p.read_bytes())


def affine_map(v, perm, shift):
    return shift ^ sum(1<<t for s,t in enumerate(perm) if (v>>s)&1)


def relabel(group, maps):
    """Maps from each member's whole nine-cube to the representative's cube."""
    _, axis, side = group[0]
    axes = [d for d in range(9) if d!=axis]
    for (name, a, b), (off, pm) in zip(group, maps, strict=True):
        other = [d for d in range(9) if d!=a]
        inv = [0]*9
        inv[a] = axis
        for k,j in enumerate(pm):
            inv[other[j]] = axes[k]
        delta = ((side^b)<<a) | sum(1<<other[i] for i in range(8) if (off>>i)&1)
        yield name,[affine_map(v,inv,affine_map(delta,inv,0)) for v in range(512)]


def retained(p):
    for start in range(8,137,16):
        yield start,p[8:start]+p[start+48:184]


def reference_anchors(bank):
    anchors = {}
    # Repeated donors often share an actual labelled interval. Only a single
    # source is needed for any one mask.
    for name,p in bank.items():
        for start,subset in retained(p):
            anchors.setdefault(bitset(subset),f"R292:{name}:{start}:identity")
    changed = read(next(R297.parent.glob("290-*/seeds.json")))["9"]["path"]
    for start in range(12,109,12):
        anchors.setdefault(bitset(changed[12:start]+changed[start+72:180]),f"R292:changed-9:{start}:identity")
    for p in sorted(R297.parent.glob("291-*/full-cube/sparse/indices-*-loss-all-target-192.json")):
        r=read(p)
        if r["status"]=="excluded" and r["loss"] is None and r["target"]==192:
            anchors[bitset(r["anchors"])] = f"R291:{r['case']}:identity"
    return anchors


def historical(groups,maps,bank,base):
    anchors = dict(base)
    old = {}
    for name,mapping in relabel(groups,maps):
        q = [mapping[v] for v in bank[name]]
        old[bitset(q)] = (183 if name=="191-9" else 188,name)
        for start,subset in retained(q):
            anchors.setdefault(bitset(subset),f"R292:{name}:{start}:face-map")
    return sorted(anchors.items(),key=lambda x:(x[0].bit_count(),x[1])),old


def blocks(graph):
    """Edge-biconnectivity is insufficient here: split at articulation vertices."""
    time = {}
    low = {}
    stack = []
    parts = []
    def dfs(v, previous):
        time[v] = low[v] = len(time)
        for u in graph[v]:
            if u not in time:
                stack.append((v,u))
                dfs(u,v)
                low[v]=min(low[v],low[u])
                if low[u]>=time[v]:
                    vertices = set()
                    while True:
                        edge=stack.pop()
                        vertices.update(edge)
                        if edge==(v,u):
                            break
                    parts.append(vertices)
            elif u!=previous and time[u]<time[v]:
                low[v]=min(low[v],time[u])
                stack.append((v,u))
    if len(graph)==1:
        return [set(graph)]
    dfs(next(iter(graph)),None)
    assert len(time)==len(graph) and not stack
    return parts


def sizes(union, old):
    even=(union&EVEN).bit_count()
    n=union.bit_count()
    bound=min(n,2*min(even,n-even)+1)-1
    for oldset,(maximum,_) in old.items():
        bound=min(bound,maximum+(union&~oldset).bit_count()-1)
    return bound


def corridor_bound(pins, domain, ends, old):
    fixed=components(pins)
    if fixed is None:
        return -1,"cycle"
    groups=fixed+[[v] for v in sorted(domain-pins)]
    position={v:i for i,part in enumerate(groups) for v in part}
    graph=[set() for _ in groups]
    for v in domain:
        a=position[v]
        for w in NEAR[v]&domain:
            b=position[w]
            if a!=b:
                graph[a].add(b)
    graph=dict(enumerate(graph))
    terminal=[position[v] for v in ends]
    if len(terminal)==2 and terminal[0]==terminal[1]:
        c=groups[terminal[0]]
        return (len(c)-1 if set(c)==pins else -1),"sealed"
    parts=blocks(graph)
    memberships=defaultdict(list)
    regions=[]
    for i,part in enumerate(parts):
        regions.append(bitset(v for node in part for v in groups[node]))
        for node in part:
            memberships[node].append(i)
    tree=defaultdict(list)
    for node,incident in memberships.items():
        if len(incident)>1:
            cut=len(regions)
            regions.append(bitset(groups[node]))
            for j in incident:
                tree[j].append(cut)
                tree[cut].append(j)
    leaves=[j for j in range(len(parts)) if len(tree[j])<=1]
    starts=memberships[terminal[0]] if terminal else leaves
    finishes=set(memberships[terminal[1]] if len(terminal)>1 else leaves)
    needed=bitset(pins)
    maximum=-1
    for start in starts:
        todo=[(start,-1,regions[start])]
        for at,parent,sites in todo:
            if at in finishes and needed&sites==needed:
                maximum=max(maximum,sizes(sites,old))
            for nxt in tree[at]:
                if nxt!=parent:
                    todo.append((nxt,at,sites|regions[nxt]))
    return maximum,"block-cut"


def branch(pins,domain,base_end,required_end,twin,anchors,old):
    yes={v^twin for v in base_end-required_end}
    no={v^twin for v in required_end}
    stopped={v for v in pins if len(NEAR[v]&domain)==1}|set(required_end)
    if len(stopped)>2:
        return "endpoints",-1
    result=propagate(pins|yes,domain-no,stopped)
    if result is None:
        return "degree",-1
    fixed,possible=result
    stops=stopped | {v for v in fixed if len(NEAR[v]&possible)==1}
    mask=bitset(fixed)
    for required,tag in anchors:
        if required.bit_count()>len(fixed):
            break
        if required&mask==required:
            return tag,191
    upper=sizes(bitset(possible),old)
    if upper<192:
        return "size-overlap",upper
    return tuple(reversed(corridor_bound(fixed,possible,stops,old)))


def analyse(i, group, maps, bank, base):
    name,axis,side=group[0]
    path=bank[name]
    pins,domain,ends,isolated=fixed_face(9,path,[],axis,side)
    twin=1<<axis
    forced={v for v in ends if v^twin not in domain}
    choices=sorted(v for v in ends-forced if v^twin not in pins)
    anchors,old=historical(group,maps,bank,base)
    rows=[]
    for count in range(3-len(isolated)-len(forced)):
        for picked in combinations(choices,count):
            stop=forced|set(picked)
            reason,upper=branch(pins,domain,ends,stop,twin,anchors,old)
            rows.append([sorted(stop),reason,upper])
    highest=max((r[2] for r in rows),default=-1)
    # The actual donor is a feasible completion of 191 edges in exactly one case.
    donor_stop=sorted(v for v in ends if v^twin not in path)
    known,=[r for r in rows if r[0]==donor_stop]
    assert known[2]>=191
    return dict(group=i,representative=group[0],labelled=len(group),choices=len(choices),
                required_stops=sorted(forced),isolated=sorted(isolated),upper=highest,
                outcomes=rows,closed=highest<192,open_branches=sum(r[2]>=192 for r in rows))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--start",type=int,default=0)
    parser.add_argument("--count",type=int)
    parser.add_argument("--cases",type=Path)
    parser.add_argument("--output",type=Path,default=HERE/"corridors.jsonl")
    args=parser.parse_args()
    groups=read(R297/"faces-archive.json")
    maps=read(R297/"face-archive-isometries.json")["maps"]
    bank={f"191-{i}":r["vertex_sequence"] for i,r in enumerate(read(R297.parents[1]/"work"/"bank9.json"))}
    base=reference_anchors(bank)
    old={r["group"] for r in map(json.loads,args.output.read_bytes().splitlines())} if args.output.exists() else set()
    ids=read(args.cases) if args.cases else list(range(len(groups)))
    selected=ids[args.start:args.start+args.count if args.count is not None else None]
    counts=Counter()
    with args.output.open("a",encoding="utf8") as out:
        for i in selected:
            if i in old:
                continue
            row=analyse(i,groups[i],maps[i],bank,base)
            print(json.dumps(row,separators=(",",":")),file=out,flush=True)
            counts["closed" if row["closed"] else "open"]+=1
            if sum(counts.values())%25==0:
                print(i,dict(counts),flush=True)
    print(dict(counts),flush=True)


if __name__=="__main__":
    main()
