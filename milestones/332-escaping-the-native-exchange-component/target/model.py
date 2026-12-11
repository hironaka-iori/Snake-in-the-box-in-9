"""Project the native runs onto their four pairs of tips and search the opposite facet."""
from collections import defaultdict
import gzip
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
PREV=M/'331-rebuilding-the-longer-return'
sys.path.insert(0,str(M/'326-rebuilding-two-connectors'))
from decisions import G,interval,rebuild,save
from threshold import returns

N=[tuple(v^(1<<i) for i in range(8)) for v in range(256)]

def read(p):
    raw=p.read_bytes()
    return json.loads(gzip.decompress(raw) if p.suffix=='.gz' else raw)

def catalogue(ids,extra):
    a,b=read(PREV/'census.json')['fixed']
    short,=read(PREV/'maximum-18.json.gz')
    paths=read(PREV/'maximum-59.json.gz')
    if 42 in extra:
        a=[42]+a
    if 193 in extra:
        b=[193]+b
    records=[]
    for i in ids:
        paths_here=[a,b,short,paths[i]]
        native=set().union(*paths_here)
        assert len(native)==sum(map(len,paths_here))
        for p in paths_here:
            for j,v in enumerate(p):
                assert native.intersection(N[v])==set(p[max(0,j-1):j]+p[j+1:j+2])
        pairs=tuple(tuple(sorted((p[0],p[-1]))) for p in paths_here)
        records.append(dict(id=i,native=native,pairs=pairs))
    return records

def admissible_far(row):
    native,pairs=row['native'],row['pairs']
    ports=set(pairs[2]+pairs[3])
    fixed=native|{v+256 for v in ports}
    deg={v:len(fixed.intersection(interval.N[v])) for v in range(512)}
    assert max(deg[v] for v in fixed)<=2
    components={}
    for v in sorted(fixed):
        if v in components:
            continue
        queue=[v]
        components[v]=v
        for w in queue:
            for u in fixed.intersection(interval.N[w]):
                if u not in components:
                    components[u]=v
                    queue.append(u)
    available=set(ports)
    for w in range(256):
        if w in ports:
            continue
        neighbours=fixed.intersection(interval.N[w+256])
        if (len(neighbours)<=2 and all(deg[v]<2 for v in neighbours)
                and len({components[v] for v in neighbours})==len(neighbours)):
            available.add(w)
    return available

def paired_cycles(pairs,allowed):
    # A second connection between the ends of a native run closes a cycle.
    cuts=set()
    for a,b in pairs:
        if not {a,b}<=allowed:
            continue
        distances={b:0}
        queue=[b]
        for v in queue:
            for w in N[v]:
                if w in allowed and w not in distances:
                    distances[w]=distances[v]+1
                    queue.append(w)
        if a not in distances:
            continue
        limit=min(9,distances[a]+2)
        paths=[[a]]
        found=0
        for p in paths:
            if found>=96:
                break
            for w in N[p[-1]]:
                if w not in allowed or w in p or len(p)+distances.get(w,99)>limit:
                    continue
                if any((w^v).bit_count()==1 for v in p[:-1]):
                    continue
                if w==b:
                    cuts.add(tuple(sorted(p+[w])))
                    found+=1
                else:
                    paths.append(p+[w])
    return sorted(cuts)

def encode(rows,minimum):
    pairs=rows[0]['pairs']
    assert all(r['pairs'][:3]==pairs[:3] for r in rows)
    long_tips=[set(r['pairs'][3]) for r in rows]
    compulsory=set(pairs[2])|set.intersection(*long_tips)
    varying=set.union(*long_tips)-compulsory
    native_tips=set().union(*pairs[:3])|compulsory
    candidates=[admissible_far(r) for r in rows]
    possible=set.union(*candidates)
    f=G.Formula()
    x={v:f.variable() for v in sorted(possible)}
    selectors=[f.variable() for r in rows]
    f.clauses.append(selectors)
    crossing={v:f.variable() for v in sorted(varying)}
    for selector,allowed in zip(selectors,candidates):
        f.clauses.extend([-selector,-x[v]] for v in sorted(possible-allowed))
    for selector,tips in zip(selectors,long_tips):
        f.clauses.extend([-selector,z if v in tips else -z] for v,z in crossing.items())
    for v,z in crossing.items():
        f.clauses.append([-z,x[v]])
    for v in sorted(compulsory):
        f.clauses.append([x[v]])
    for pair in pairs[:2]:
        f.clauses.append([x[v] for v in pair if v in x])
    ends={v:f.variable() for v in x}
    optional=pairs[0]+pairs[1]
    f.exactly(list(ends.values())+[-x[v] for v in optional if v in x],
              2-sum(v not in x for v in optional))
    for v,z in x.items():
        neighbours=[x[w] for w in N[v] if w in x]
        tip=ends[v]
        f.clauses.append([-tip,z])
        options=[(1,[-crossing[v]]),(0,[crossing[v]])] if v in crossing else [(int(v in native_tips),[])]
        for cross,condition in options:
            G.bounds(f,neighbours,1-cross,2-cross,condition+[-z])
            G.bounds(f,neighbours,0,1-cross,condition+[-tip])
            G.bounds(f,neighbours,2-cross,len(neighbours),condition+[-z,tip])
    common=set.intersection(*(r['native'] for r in rows))
    parities={tuple(sum(v.bit_count()%2==q for v in r['native']) for q in (0,1)) for r in rows}
    assert len(parities)==1
    counts,=parities
    for q in (0,1):
        # Opposite facet v+256 has parity opposite to its eight-bit projection v.
        side=[z for v,z in x.items() if v.bit_count()%2!=q]
        need=(minimum+1)//2-counts[q]
        f.at_most([-z for z in side],len(side)-need)
    if minimum%2==0:
        required=minimum+1-sum(counts)
        f.at_most([-z for z in x.values()],len(x)-required)
    G.face_bounds(f,x)
    returns.face_four(f,x,common)
    cuts=paired_cycles(pairs[:3],possible)
    f.clauses.extend([-x[v] for v in ring] for ring in cuts)
    constrained=defaultdict(list)
    for row,sel in zip(rows,selectors):
        constrained[row['pairs'][3]].append(sel)
    long_cut_count=0
    for pair,sels in sorted(constrained.items()):
        for cycle in paired_cycles([pair],possible):
            clause=[-x[v] for v in cycle]
            if len(sels)==len(rows):
                f.clauses.append(clause)
            else:
                f.clauses.extend([-s]+clause for s in sels)
            long_cut_count+=1
    return f,x,selectors,dict(native_parities=counts,fixed_tip_pairs=pairs[:3],
            long_tip_pairs=sorted(constrained),possible_opposite_sites=len(possible),
            initial_cycle_count=len(cuts)+long_cut_count)

def dynamic_cut(f,x,rows,selectors,ring):
    # Determine precisely which native choices these far sites rule out.
    far={v for v in ring if v>=256}
    assert far
    forbidden=[]
    for row,sel in zip(rows,selectors):
        sites=row['native']|far
        adj={v:sites.intersection(interval.N[v]) for v in sites}
        if any(len(neighbours)>2 for neighbours in adj.values()):
            forbidden.append(sel)
            continue
        leaves=[v for v in sites if len(adj[v])<=1]
        for v in leaves:
            for w in adj[v]:
                adj[w].remove(v)
                if len(adj[w])==1:
                    leaves.append(w)
            adj[v].clear()
        if any(adj.values()):
            forbidden.append(sel)
    assert forbidden
    clause=[-x[v-256] for v in sorted(far)]
    if len(forbidden)==len(rows):
        f.clauses.append(clause)
    else:
        f.clauses.extend([-s]+clause for s in forbidden)

def cases(ids):
    groups=defaultdict(list)
    for row in catalogue(ids,[]):
        groups[row['pairs'][3]].append(row['id'])
    return sorted(groups.values(),key=lambda g:(len(g),g))
