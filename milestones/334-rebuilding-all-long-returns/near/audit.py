"""Recover seed isometries, verify each saved sequence, and test the shorter-return substitution."""
from collections import Counter,defaultdict
from itertools import groupby
import json
from scan import HERE,G,inputs,read


def main():
    fixed=read(G/'census.json')['fixed']
    a,b=fixed;a=[42]+a
    unique,=read(G/'maximum-18.json.gz')
    needed=defaultdict(set)
    files=sorted(HERE.glob('witness-*.json'))+sorted(HERE.glob('exchanged-*.json'))+sorted(HERE.glob('mirror-1*.json'))
    for f in files:
        r=read(f)
        if 'source_bank' in r:needed[r['source_bank']].add(r['archive_index'])
    banks={k:{i:p for i,p in enumerate(inputs(k)) if i in targets} for k,targets in needed.items()}
    receipt={};substitute={}
    for f in files:
        r=read(f);p=r['vertices'];s=r['short'];l=r['long']
        assert len(p)==len(set(p)) and min(p)>=0 and max(p)<512
        for i,u in enumerate(p):
            for j in range(i):
                assert ((u^p[j]).bit_count()==1)==(i==j+1)
        assert len(p)==r['edges']+1
        groups=[list(g) for _,g in groupby(p,lambda v:v>=256)]
        assert {frozenset(q) for q in groups if q[0]<256}=={frozenset(q) for q in (a,b,s,l)}
        assert {frozenset(s),frozenset(l)}<={frozenset(q) for q in groups[1:-1] if q[0]<256}
        pairs=len(p)*(len(p)-1)//2
        if 'source_bank' in r:
            original=banks[r['source_bank']][r['archive_index']]
            images=r['axis_images'];t=r['shift']
            assert sorted(images)==list(range(9))
            assert p==[t^sum((v>>k&1)<<images[k] for k in range(9)) for v in original]
        if f.name.startswith('witness-188-12-35'):
            near=set(a+b+l+unique);F={u for u in p if u>=256};W=near|F
            adj={v:[v^(1<<d) for d in range(9) if v^(1<<d) in W] for v in W}
            assert [v for v in W if len(adj[v])>=3]==[417]
            assert set(adj[417])=={385,481,161}
            covered={417};branches=[]
            for start in adj[417]:
                q=[417,start]
                while len(adj[q[-1]])>1:
                    q.append(next(u for u in adj[q[-1]] if u!=q[-2]))
                assert not (set(q[1:])&covered)
                covered.update(q[1:])
                branches.append(q)
            assert covered==W
            substitute[f.name]=dict(resulting_vertices=len(W),branch=417,branches=branches,
                                   mandatory_deletion_alternatives=[385,481])
        receipt[f.name]=dict(edges=len(p)-1,pairs=pairs,native_exact=True,
                             source_isometry_recovered='source_bank' in r,
                             return_lengths=[len(s)-1,len(l)-1],return_tips=[[s[0],s[-1]],[l[0],l[-1]]])
    (HERE/'witness-replay.json').write_text(json.dumps(receipt,indent=1)+'\n')
    (HERE/'short-substitution.json').write_text(json.dumps(substitute,indent=1)+'\n')
    print(len(receipt),sum(r['pairs'] for r in receipt.values()),len(substitute))


if __name__=='__main__':main()
