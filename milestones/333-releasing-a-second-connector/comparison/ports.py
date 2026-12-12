"""Enumerate high Q7 completions, retaining any specified parent connectors."""
from itertools import combinations,groupby
from pathlib import Path
import json
from witnesses import checked

HERE=Path(__file__).resolve().parent


def vertices(bits):
    while bits:
        first=bits&-bits
        yield first.bit_length()-1
        bits^=first


def enumerate_paths(p,n,axis,side,kept):
    near={v for v in p if v>>axis&1==side}
    groups=[list(q) for _,q in groupby(p,lambda v:v>>axis&1)]
    anchors=near|{v for i in kept for v in groups[i]}
    mask=lambda sites:sum(1<<v for v in sites)
    N=[mask(v^1<<b for b in range(n)) for v in range(1<<n)]
    required=mask(anchors)
    fat={v for v in anchors if (N[v]&required).bit_count()==2}
    possible=mask(v for v in range(1<<n) if v>>axis&1!=side and v not in anchors
                  and (N[v]&required).bit_count()<=2 and not any(N[u]>>v&1 for u in fat))
    order=sorted(vertices(possible),key=lambda v:(N[v]&possible).bit_count(),reverse=True)
    models=[]
    visited=0
    def walk(selected,available):
        nonlocal visited
        visited+=1
        possible_size=selected.bit_count()+available.bit_count()
        if possible_size<len(p): return
        if possible_size==len(p):
            selected|=available
            available=0
        if not available:
            ends=[v for v in vertices(selected) if (selected&N[v]).bit_count()!=2]
            if len(ends)!=2 or any((selected&N[v]).bit_count()!=1 for v in ends):return
            q=[ends[0]];prev=0
            while q[-1]!=ends[1]:
                step=(N[q[-1]]&selected)&~prev
                assert step.bit_count()==1
                prev=1<<q[-1]
                q.append(step.bit_length()-1)
            if len(q)==selected.bit_count():
                checked(q,n);models.append(q)
            return
        v=next(v for v in order if available>>v&1)
        rest=available^(1<<v)
        walk(selected,rest)
        after=selected|(1<<v)
        new=rest
        neighbours=N[v]&selected
        for u in vertices(neighbours):
            if (N[u]&after).bit_count()==2:new&=~N[u]
        if neighbours.bit_count()==2:
            new&=~N[v]
        else:
            for w in vertices(new&N[v]):
                if (N[w]&after).bit_count()>2:new^=1<<w
        walk(after,new)
    walk(required,possible)
    return dict(kept=list(kept),fixed=len(anchors),eligible=possible.bit_count(),states=visited,
                maximum=max((len(q)-1 for q in models),default=None),
                counts={e:sum(len(q)-1==e for q in models) for e in sorted({len(q)-1 for q in models})},
                paths=models)


def main():
    d=json.loads((HERE/'q7-candidate.json').read_bytes())['example']
    p=d['placed_parent']
    results=[]
    for k in (3,2,1):
        for kept in combinations((2,4,6),k):
            r=enumerate_paths(p,7,d['target_axis'],d['target_side'],kept)
            results.append(r)
            print(kept,r['maximum'],r['counts'],r['states'],flush=True)
            (HERE/'q7-ports.json').write_text(json.dumps(results,separators=(',',':'))+'\n')


if __name__=='__main__':main()
