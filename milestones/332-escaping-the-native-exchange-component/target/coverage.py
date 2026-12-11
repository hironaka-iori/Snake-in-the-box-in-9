"""Inventory proof dependencies and verify all ordered witnesses by direct pair comparison."""
from collections import Counter
from hashlib import sha256
from itertools import combinations,groupby
from model import HERE,PREV,catalogue,read,save

results=read(HERE/'results.json')
proofs={}
ceilings={}
witnesses={}
for r in results:
    if r['status']=='excluded':
        assert r['replay'].startswith('VERIFIED UNSAT ') and r['maximum_archive_far_omissions'] is None
        p=HERE/'proofs'/r['proof']
        assert p.stat().st_size==r['compressed_bytes'] and p.stem==r['cnf_sha256']+'.lrat'
        if r.get('square_residual'):
            for i in r['ids']:
                d=r['extended_prerequisite_digests'][str(i)]
                assert any(z['cnf_sha256']==d and z['status']=='excluded' and z['extensions']==[42,193]
                           and i in z['ids'] and z['minimum']<=r['minimum'] for z in results)
        for i in r['ids']:
            key=(tuple(r['extensions']),i)
            ceilings[key]=min(ceilings.get(key,1000),r['minimum']-1)
        proofs[p.name]=dict(compressed_bytes=p.stat().st_size,compressed_sha256=sha256(p.read_bytes()).hexdigest())
    elif r['status']=='witness' and r['file'] not in witnesses:
        w=read(HERE/r['file'])
        p=w['vertices']
        n=len(p)
        assert n==len(set(p))==w['edges']+1 and all(0<=v<512 for v in p)
        edges={frozenset((x,y)) for x,y in combinations(p,2) if (x^y).bit_count()==1}
        assert edges=={frozenset(edge) for edge in zip(p,p[1:])}
        row,=catalogue([w['long_index']],w['extensions'])
        assert set(v for v in p if v<256)==row['native']
        parts=[list(g) for _,g in groupby(p,key=lambda v:v>>8)]
        internal={tuple(sorted((q[0],q[-1]))) for q in parts[1:-1] if q[0]<256}
        assert set(row['pairs'][2:])<=internal
        witnesses[r['file']]=dict(edges=n-1,vertices=n,pairs=n*(n-1)//2,long_index=w['long_index'],
            extensions=w['extensions'],horizontal_run_edges=[len(q)-1 for q in parts])
assert set(proofs)=={p.name for p in (HERE/'proofs').glob('*.gz')}
assert set(witnesses)=={p.name for p in HERE.glob('witness-*.json')}
eligible=next(r['ids'] for r in read(PREV/'geometry/classification.json.gz')['extensions']
              if r['added_to_12'] and r['added_to_35'])
groups=[]
for ext,ids in (([42,193],eligible),([193],eligible),([42],[378,383])):
    bounds={i:ceilings[(tuple(ext),i)] for i in ids}
    groups.append(dict(extensions=ext,maxima_upper_bounds=bounds))
save(HERE/'coverage.json',dict(placement_groups=groups,proofs=proofs,witnesses=witnesses,
    compressed_bytes=sum(v['compressed_bytes'] for v in proofs.values()),
    decision_status_counts=Counter(r['status'] for r in results)))
print(len(proofs),'checked proofs;',len(witnesses),'verified witnesses')
