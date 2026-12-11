"""Check every saved source isometry, qualifying placement and example sequence."""
from collections import Counter
from itertools import groupby
import gzip
import json
from alignment import HERE,inputs


def pairs(p,n):
    assert len(set(p))==len(p) and min(p)>=0 and max(p)<1<<n
    assert all(((v^w).bit_count()==1)==(j-i==1)
               for j,w in enumerate(p) for i,v in enumerate(p[:j]))


def partition(p,axis):
    return [list(r) for _,r in groupby(p,lambda v:(v>>axis)&1)]


def move_path(p,axis,shift):
    return [shift^sum(((v>>b)&1)<<a for b,a in enumerate(axis)) for v in p]


def run(n):
    sources,targets=inputs(n)
    targets={k:p for k,p in targets.values()}
    rows=json.loads(gzip.decompress((HERE/f'q{n}-placements.json.gz').read_bytes()))
    stats=Counter()
    for p in targets.values():
        pairs(p,n)
    for word in {r['source_word'] for r in rows}:
        pairs(sources[bytes.fromhex(word)][1],n)
    for row in rows:
        _,p=sources[bytes.fromhex(row['source_word'])]
        q=targets[row['target']]
        a=row['axes']
        assert sorted(a)==list(range(n))
        assert a[row['source_axis']]==row['target_axis']
        paths=[move_path(p,a,row['shift']),q]
        groups=[partition(w,row['target_axis']) for w in paths]
        idx=[row['source_run'],row['target_run']]
        returned=[g[k] for g,k in zip(groups,idx)]
        assert all(0<k<len(g)-1 for g,k in zip(groups,idx))
        assert all((v>>row['target_axis'])&1==row['side'] for s in returned for v in s)
        assert len(returned[1])-len(returned[0])==row['gain']
        rest=[]; interior=[]; ports=[]
        for g,k in zip(groups,idx):
            r={frozenset(s) for j,s in enumerate(g) if j!=k
               and (s[0]>>row['target_axis'])&1==row['side']}
            rest.append(r)
            interior.append({frozenset(s) for s in g[1:-1]}&r)
            ports.append({v for i,s in enumerate(g) if frozenset(s) in r for v in
                          ([s[0]] if i else [])+([s[-1]] if i<len(g)-1 else [])})
        assert rest[0]==rest[1] and len(rest[0])>=2
        shared=interior[0]&interior[1]
        assert len(shared)==row['other_nonterminal']>0
        assert (ports[0]==ports[1])==row['outside_ports_fixed']
        assert max(len(s)-1 for s in rest[0] if shared-{s})==row['arm']
        old,new=returned
        missing=set(old)-set(new)
        assert len(missing)==row['dropped']
        assert len({old[0],old[-1]}-{new[0],new[-1]})==row['moved_ports']
        if row['moved_ports']==0 and row['dropped']==1:
            if new[0]!=old[0]:
                new=new[::-1]
            (x,)=missing
            t=old.index(x)
            assert new[:t]==old[:t] and new[t+3:]==old[t+1:]
            u,v=old[t-1],old[t+1]
            k=u^new[t]
            assert k.bit_count()==1 and k not in (x^u,x^v)
            assert v^new[t+2]==k and new[t+1]^k in (x,x^u^v)
        stats[row['gain'],row['moved_ports']]+=1
    report=json.loads((HERE/f'q{n}.json').read_bytes())
    for r in report['witnesses'].values():
        for p in (r['before'],r['after']):
            pairs(p,n)
    print(n,len(rows),sorted(stats.items()))


for dimension in (6,7,8):
    run(dimension)
