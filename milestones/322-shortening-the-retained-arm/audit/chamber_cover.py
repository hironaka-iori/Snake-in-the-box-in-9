"""Enumerate native-facet configurations independently of the producing search."""
from functools import cache
from hashlib import sha256

N = [set(v^(1<<b) for b in range(8)) for v in range(256)]


@cache
def runs(core):
    # A breadth-first expansion of both ends discovers every longer induced run.
    pending=[core]
    seen={core}
    for p in pending:
        occupied=set(p)
        for end,left in ((p[0],True),(p[-1],False)):
            for x in N[end]-occupied:
                if len(N[x]&occupied)!=1:
                    continue
                a=(x,)+p if left else p+(x,)
                if a not in seen:
                    pending.append(a)
                    seen.add(a)
    return pending


@cache
def valid_extras(holes):
    result=[]
    for mask in range(1<<len(holes)):
        remaining={v for i,v in enumerate(holes) if mask>>i & 1}
        edges=sum(len(N[v]&remaining) for v in remaining)//2
        if any(len(N[v]&remaining)>2 for v in remaining):
            continue
        sites=remaining.copy()
        components=0
        while remaining:
            components+=1
            queue=[remaining.pop()]
            for v in queue:
                nxt=remaining&N[v]
                remaining-=nxt
                queue.extend(nxt)
        if edges+components!=len(sites):
            continue
        singleton=[v for v in sites if (N[v]&sites)==set()]
        if len(singleton)<=2 and len(set(v.bit_count()%2 for v in singleton))<=1:
            result.append(sites)
    return result


def canon(p,sites):
    candidates=[]
    for r in (p,p[::-1]):
        axes=list(dict.fromkeys(x^y for x,y in zip(r,r[1:])))
        assert len(axes)==8
        def map_vertex(x):
            return sum(1<<i for i,a in enumerate(axes) if (x^r[0])&a)
        candidates.append((list(map(map_vertex,r)),sorted(map_vertex(v) for v in sites)))
    return min(candidates)


def coverage(row,catalogue,masks,shape,match):
    deps=set()
    matched=set()
    found=set()
    for p in runs(tuple(row['core'])):
        signature=shape(p).hex()
        if signature in row['inherited_runs']:
            dep=match(p,row['inherited_runs'][signature])
            matched.add(signature)
            deps.add(dep)
            continue
        occupied=set(p)
        holes=tuple(v for v in range(256) if v not in occupied and not(N[v]&occupied))
        for sites in valid_extras(holes):
            run,extra=canon(p,sites)
            native=sorted(set(run)|set(extra))
            key=sha256(bytes(native)).hexdigest()[:24]
            found.add(key)
            if row['complete']:
                entry=masks[key]
                assert entry['occupied']==native
                assert all(entry['cases'].get(str(i),{}).get('status') in ('excluded','parity') and
                           not entry['cases'][str(i)].get('pins') for i in (0,1))
    assert found==set(row['occupancies'])
    assert matched==row['inherited_runs'].keys()
    return deps
