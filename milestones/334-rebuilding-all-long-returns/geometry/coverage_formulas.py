"""Reconstruct formula dimensions and model domains without storing clauses or large certificates."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

ADJ=[tuple(v^(1<<i) for i in range(8)) for v in range(256)]
N4=[sum(1<<(v^(1<<i)) for i in range(4)) for v in range(16)]

def bits(s):
    return sum(1<<x for x in s)

def vertices(s):
    while s:
        bit=s&-s
        s-=bit
        yield bit.bit_length()-1

@lru_cache(None)
def capacity4():
    """Maximum linear-forest size in every induced subgraph of Q4."""
    table=bytearray(65536)
    for s in range(1,65536):
        unseen=s
        forest=True
        while unseen and forest:
            start=unseen&-unseen
            front=start
            count=degrees=0
            unseen^=start
            while front:
                x=front&-front
                front^=x
                nb=N4[x.bit_length()-1]&s
                d=nb.bit_count()
                if d>2:
                    forest=False
                    break
                degrees+=d
                count+=1
                more=nb&unseen
                unseen^=more
                front|=more
            if degrees!=2*(count-1):
                forest=False
        table[s]=s.bit_count() if forest else max(table[s^(1<<i)] for i in vertices(s))
    return table

@lru_cache(None)
def slices(d):
    out=[]
    for ax in combinations(range(8),d):
        offsets=[sum(((w>>j)&1)<<i for j,i in enumerate(ax)) for w in range(1<<d)]
        for v in range(256):
            if v&offsets[-1]:
                continue
            face=[v|w for w in offsets]
            out.append((bits(face),face))
    return out

@lru_cache(None)
def totalizer(n,k):
    if k<0:
        return 0,1
    if k>=n:
        return 0,0
    @lru_cache(None)
    def tree(size):
        if size==1:
            return 0,0,1
        left=tree(size//2)
        right=tree(size-size//2)
        width=min(k+1,size)
        additions=sum(min(right[2],width-i)+1 for i in range(left[2]+1))-1
        return left[0]+right[0]+width,left[1]+right[1]+additions,width
    aux,clauses,_=tree(n)
    return aux,clauses+1

def degree_clauses(n,l,u):
    if l>n or u<0:
        return 1
    return (comb(n,u+1) if u<n else 0)+(comb(n,n-l+1) if l>0 else 0)

def cycles(pair,allowed):
    """Count induced opposite routes between the tips through at most the stored distance limit."""
    a,b=pair
    if a not in allowed or b not in allowed:
        return 0
    distance={b:0}
    todo=[b]
    for v in todo:
        for w in ADJ[v]:
            if w in allowed and w not in distance:
                distance[w]=distance[v]+1
                todo.append(w)
    if a not in distance:
        return 0
    length=min(distance[a]+2,9)
    count=0
    def paths(v,chosen,unused,d):
        nonlocal count
        if d==length or count>=96:
            return
        following=set(ADJ[v])&unused
        if b in following:
            count+=1
            # A longer continuation via another vertex would subsequently have
            # a chord from the previous vertex v to b.
            return
        remaining=unused-set(ADJ[v])
        for w in following:
            if distance.get(w,256)<=length-d-1:
                paths(w,chosen|{w},remaining,d+1)
    paths(a,{a},allowed-{a},0)
    return count

def blocked_by_ring(native,far):
    sites=set(native)|set(far)
    adj={v:{v^(1<<i) for i in range(9)}&sites for v in sites}
    if any(len(n)>2 for n in adj.values()):
        return True
    unseen=set(sites)
    while unseen:
        queue=[unseen.pop()]
        degrees=0
        for v in queue:
            degrees+=len(adj[v])
            neighbours=adj[v]&unseen
            unseen-=neighbours
            queue.extend(neighbours)
        if degrees>=2*len(queue):
            return True
    return False

def dimensions(rows,level,record,extra_literals=0):
    near=[r['native'] for r in rows]
    domains=[r['far'] for r in rows]
    available=set.union(*domains)
    n=len(available)
    first=rows[0]['pairs']
    optional=set(first[0]+first[1])
    long=[set(r['pairs'][3]) for r in rows]
    force=set(first[2])|set.intersection(*long)
    variable=set.union(*long)-force
    fixed_tips=optional|force
    # One opposite occupancy bit and one terminal indicator for every available vertex.
    nv=2*n+len(rows)+len(variable)
    nc=1+sum(n-len(s) for s in domains)+len(rows)*len(variable)+len(variable)+len(force)+2+n+extra_literals
    def add_card(m,k):
        nonlocal nv,nc
        variables,clauses=totalizer(m,k)
        nv+=variables
        nc+=clauses
    opt=len(optional&available)
    budget=2-(4-opt)
    add_card(n+opt,budget)
    add_card(n+opt,n+opt-budget)
    for v in available:
        horizontal=len(set(ADJ[v])&available)
        for cross in ((0,1) if v in variable else [int(v in fixed_tips)]):
            nc+=degree_clauses(horizontal,1-cross,2-cross)
            nc+=degree_clauses(horizontal,0,1-cross)
            nc+=degree_clauses(horizontal,2-cross,horizontal)
    parity=tuple(sum(v.bit_count()%2==q for v in near[0]) for q in (0,1))
    for q in (0,1):
        size=sum(v.bit_count()%2!=q for v in available)
        add_card(size,size-(level+1)//2+parity[q])
    if level%2==0:
        add_card(n,n-level-1+sum(parity))
    active=bits(available)
    for d,cap in ((2,3),(3,5)):
        nc+=sum(comb((active&face).bit_count(),cap+1) for face,_ in slices(d))
    common=set.intersection(*near)
    small=capacity4()
    for d in (3,4):
        for _,face in slices(d):
            low=bits(i for i,v in enumerate(face) if v in available)
            high=bits(i for i,v in enumerate(face) if v in common) if d==3 else 0
            # Local images of the mixed faces use Q4 bit 3 for the native facet.
            cap=small[low|(high<<8)]-high.bit_count()
            size=low.bit_count()
            if cap<size:
                clauses=comb(size,cap+1)
                if clauses<=64:
                    nc+=clauses
                else:
                    add_card(size,cap)
    rings=sum(cycles(p,available) for p in first[:3])
    nc+=rings
    long_counts=Counter(r['pairs'][3] for r in rows)
    for p,multiplicity in long_counts.items():
        count=cycles(p,available)
        rings+=count
        nc+=count*(1 if len(long_counts)==1 else multiplicity)
    assert rings==record['initial_cycle_count']
    for ring in record['cycle_cuts']:
        far={v for v in ring if v>=256}
        assert far and all(v-256 in available for v in far)
        invalid=sum(blocked_by_ring(native,far) for native in near)
        assert invalid
        nc+=1 if invalid==len(rows) else invalid
    assert len(available)==record['possible_opposite_sites']
    assert list(parity)==record['native_parities']
    assert [list(p) for p in first[:3]]==record['fixed_tip_pairs']
    assert [list(p) for p in sorted(long_counts)]==record['long_tip_pairs']
    assert (nv,nc)==(record['variables'],record['clauses']),(nv,nc,record['variables'],record['clauses'])
    return nv,nc
