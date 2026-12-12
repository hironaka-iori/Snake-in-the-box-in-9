"""Independently check each new Q9 snake, its native runs and its changes from F507."""
from collections import defaultdict
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import gzip
import json

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
M=ROUND.parent


def read(p):
    return json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())


def word(p):
    def encode(q):
        seen={}
        return bytes(seen.setdefault(v^w,len(seen)) for v,w in zip(q,q[1:]))
    return min(encode(p),encode(p[::-1]))


def checked(p,n):
    assert len(p)==len(set(p)) and all(type(v)==int and 0<=v<1<<n for v in p)
    adj=0
    for j,v in enumerate(p):
        for i in range(j):
            near=(v^p[i]).bit_count()==1
            assert near==(i==j-1)
            adj+=near
    assert adj==len(p)-1
    return len(p)*(len(p)-1)//2


def parts(path):
    return [list(g) for _,g in groupby(path,lambda v:v>>8)]


def runs(p,selected):
    return [list(g) for yes,g in groupby(p,lambda v:v in selected) if yes]


def main():
    bank=M/'331-rebuilding-the-longer-return'
    fix=read(bank/'census.json')['fixed']
    short,=read(bank/'maximum-18.json.gz')
    long=read(bank/'maximum-59.json.gz')
    prev=M/'332-escaping-the-native-exchange-component'
    reference=read(prev/'archive/witness-191-5f011d52cdb6.json')['vertices']
    old=parts(reference)
    F={v for v in reference if v>=256}
    source={str(i):g for i,g in enumerate(old) if g[0]>=256}
    report={}
    equivalence=defaultdict(list)
    for f in sorted(ROUND.glob('witness-*.json')):
        d=read(f);p=d['vertices'];size=checked(p,9)
        assert len(p)==d['edges']+1
        actual=parts(p)
        assert set(d['extensions'])<={42,193}
        a=([42] if 42 in d['extensions'] else [])+fix[0]
        b=([193] if 193 in d['extensions'] else [])+fix[1]
        r=long[d['long_index']]
        ns={frozenset(g) for g in actual if g[0]<256}
        assert ns=={frozenset(g) for g in (a,b,short,r)}
        interior={frozenset(g) for g in actual[1:-1] if g[0]<256}
        assert {frozenset(short),frozenset(r)}<=interior
        new={str(i):g for i,g in enumerate(actual) if g[0]>=256}
        Fnew=set().union(*(set(g) for g in new.values()))
        matched={i:[j for j,w in new.items() if frozenset(q)==frozenset(w)] for i,q in source.items()}
        kept=[int(i) for i,v in matched.items() if v and int(i) in (1,3,5)]
        assert all(q in source for q in ('1','3','5'))
        sig=word(p)
        equivalence[sig.hex()].append(f.name)
        report[f.name]=dict(edges=d['edges'],vertices=len(set(p)),pairs=size,long_id=d['long_index'],
                    exact_native=True,nonterminal_returns=True,extensions=d['extensions'],
                    horizontal_lengths=[len(g)-1 for g in actual],new_far_runs=new,
                    old_to_new_exact=matched,retained_old_connectors=kept,
                    removed_far=sorted(F-Fnew),added_far=sorted(Fnew-F),
                    unchanged_parts_of_old_far={i:runs(q,Fnew) for i,q in source.items()},
                    transitions_sha256=sha256(sig).hexdigest())
    output=dict(original_far_runs=source,results=report,
                isometry_classes=list(equivalence.values()))
    (HERE/'witness-replay.json').write_text(json.dumps(output,indent=1)+'\n')
    for k,r in report.items():
        print(k,r['long_id'],r['retained_old_connectors'],len(r['removed_far']),len(r['added_far']))
    print('isometry class sizes',list(map(len,equivalence.values())))


if __name__=='__main__':main()
