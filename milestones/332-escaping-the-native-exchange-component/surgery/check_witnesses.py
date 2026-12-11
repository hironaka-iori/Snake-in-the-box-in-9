"""Check each ordered construction, native occupation and the two required returns."""
from itertools import combinations,groupby
import json
from splice import HERE,prior,read

arms=read(prior/'census.json')['fixed']
short,=read(prior/'maximum-18.json.gz')
long=read(prior/'maximum-59.json.gz')
checks={}
for f in sorted(HERE.glob('witness*.json')):
    r=read(f)
    p=r['vertices']
    n=len(p)
    assert n==len(set(p))==r['edges']+1 and all(0<=u<512 for u in p)
    graph={frozenset((u,v)) for u,v in combinations(p,2) if (u^v).bit_count()==1}
    assert graph=={frozenset(edge) for edge in zip(p,p[1:])}
    blocks=[list(g) for _,g in groupby(p,lambda u:u>>8)]
    native=[set(s) for s in blocks if s[0]<256]
    returned=[set(s) for s in blocks[1:-1] if s[0]<256]
    assert len(native)==4 and all(s in native for s in (set(arms[0])|{42},set(arms[1])))
    assert set(short) in returned and set(long[r['long_index']]) in returned
    checks[f.name]=dict(edges=n-1,vertices=n,pairs=n*(n-1)//2,long_index=r['long_index'])
(HERE/'witness-checks.json').write_text(json.dumps(checks,indent=2)+'\n')
print(len(checks),'ordered paths checked')
