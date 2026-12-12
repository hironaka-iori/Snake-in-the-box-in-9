"""Exhaust every opposite-facet extension of each prescribed Q6 native occupation."""
from itertools import groupby
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


def points(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b


def checked(p,n):
    assert len(p)==len(set(p)) and all(0<=v<1<<n for v in p)
    for j,w in enumerate(p):
        for i,v in enumerate(p[:j]):
            assert ((v^w).bit_count()==1)==(i==j-1)


def case(r,key,replacement=None,threshold=None):
    n=r['n'];axis=r['axis'];side=r['side']
    p=r[key];original=r['long' if key=='before' else 'short']
    changed=replacement if replacement is not None else original
    required_size=len(p) if threshold is None else threshold+1
    parts=[list(g) for _,g in groupby(p,lambda v:v>>axis&1)]
    near=({u for u in p if u>>axis&1==side}-set(original))|set(changed)
    # Keep the 4-edge unchanged nonterminal run at 1,...,13 in both cases.
    other=next(g for g in parts if set((1,13))<=(set(g)&near))
    req=near|{w^(1<<axis) for run in (changed,other) for w in [run[0],run[-1]]}
    mk=lambda s:sum(1<<v for v in s)
    N=[mk(v^(1<<j) for j in range(n)) for v in range(1<<n)]
    R=mk(req)
    A=mk(v for v in range(1<<n) if v>>axis&1!=side and v not in req
         and (N[v]&R).bit_count()<=2 and all((N[u]&R).bit_count()<2 for u in points(N[v]&R)))
    order=sorted(points(A),key=lambda v:-(N[v]&A).bit_count())
    solutions=[]
    visits=0
    def search(O,T):
        nonlocal visits
        visits+=1
        if (O|T).bit_count()<required_size:return
        if (O|T).bit_count()==required_size:O|=T;T=0
        if not T:
            ends=[u for u in points(O) if (N[u]&O).bit_count()!=2]
            if len(ends)!=2 or any((N[v]&O).bit_count()!=1 for v in ends):return
            q=[ends[0]];back=0
            while q[-1]!=ends[1]:
                v=(N[q[-1]]&O&~back).bit_length()-1
                back=1<<q[-1]
                q.append(v)
            if len(q)==O.bit_count():
                checked(q,n);solutions.append(q)
            return
        v=next(u for u in order if T>>u&1)
        after=T^(1<<v)
        search(O,after)
        O|=1<<v
        cut=N[v] if (N[v]&O).bit_count()==2 else 0
        for u in points(N[v]&O):
            if (N[u]&O).bit_count()==2:cut|=N[u]
        for u in points(N[v]&after&~cut):
            if (N[u]&O).bit_count()>2:cut|=1<<u
        search(O,after&~cut)
    search(R,A)
    longest=max((len(s)-1 for s in solutions),default=-1)
    return dict(complete_at_or_above=required_size-1,required_native=sorted(near),required_far=sorted(req-near),
                initial_optional=A.bit_count(),visited=visits,
                counts={k:sum(len(s)-1==k for s in solutions) for k in range(required_size-1,longest+1)},
                maximum=longest,extremisers=[s for s in solutions if len(s)-1==longest])


if __name__=='__main__':
    d=json.loads((HERE/'q6.json').read_bytes())
    out={k:case(d,k) for k in ['before','after']}
    (HERE/'q6-exact.json').write_text(json.dumps(out,indent=1)+'\n')
    print([(k,v['maximum'],v['counts'],v['visited']) for k,v in out.items()])
    opts=json.loads((HERE/'native-options.json').read_bytes())['q6']
    comparisons=[]
    for q in opts['longest']+opts['one_shorter']:
        for threshold in (24,20,16,1):
            c=case(d,'before',q,threshold)
            if c['maximum']>=0:break
        comparisons.append(dict(return_path=q,edges=len(q)-1,maximum=c['maximum'],
                           optimal_count=len(c['extremisers']),witness=c['extremisers'][0] if c['extremisers'] else None))
    (HERE/'q6-all-returns.json').write_text(json.dumps(comparisons,indent=1)+'\n')
    print([(x['edges'],x['maximum']) for x in comparisons])
