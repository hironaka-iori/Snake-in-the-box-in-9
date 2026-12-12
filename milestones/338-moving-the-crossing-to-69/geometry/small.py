"""Compare every 24-edge Q6 parent against every one-edge-shorter return."""
from collections import Counter
from pathlib import Path
from itertools import groupby
from importlib.util import spec_from_file_location,module_from_spec
import json

HERE=Path(__file__).resolve().parent
SOURCE=HERE.parents[1]/'335-changing-the-short-return/comparison'
spec=spec_from_file_location('six_aux',SOURCE/'six.py')
six=module_from_spec(spec)
spec.loader.exec_module(six)
parents=json.loads((SOURCE/'q6-exact.json').read_bytes())['before']['extremisers']
opts=json.loads((SOURCE/'native-options.json').read_bytes())['q6']['one_shorter']
d=json.loads((SOURCE/'q6.json').read_bytes())
assert len(parents)==28 and len(opts)==14

def opposite(p):
    return {v for v in p if v%2==0}


def check(p):
    assert len(set(p))==len(p)
    for i,x in enumerate(p):
        adjacent={x^(1<<j) for j in range(6)}&set(p)
        assert adjacent==set(p[max(0,i-1):i]+p[i+1:i+2])


def record(p,n):
    check(p)
    runs=[list(g) for _,g in groupby(p,lambda x:x%2)]
    assert all(any(set(g)==sites for g in runs[1:-1]) for sites in (set(q),{1,3,7,15,13}))
    words.append(p)


for parent in parents:
    check(parent)
six.checked=record
rows=[]
representatives={}
for j,q in enumerate(opts):
    words=[]
    result=six.case(d,'before',q,threshold=1)
    assert len(words)==sum(result['counts'].values())
    for i,parent in enumerate(parents):
        old=opposite(parent)
        score=lambda p:len(old-opposite(p))
        best=result['maximum']
        costs={L:min(score(p) for p in words if len(p)-1>=L) for L in (best-1,best)}
        jump=costs[best]-costs[best-1]
        rows.append(dict(parent=i,short=j,maximum=best,costs=costs,jump=jump))
        if best not in representatives or jump>representatives[best]['jump']:
            ex=dict(parent=i,short=j,jump=jump,old=parent,replacement=q,paths={})
            for L in costs:
                p=next(p for p in words if len(p)-1>=L and score(p)==costs[L])
                ex['paths'][L]=dict(vertices=p,edges=len(p)-1,drop=sorted(old-opposite(p)),
                                   add=sorted(opposite(p)-old))
            representatives[best]=ex
print(Counter((r['maximum'],r['jump']) for r in rows))
print(representatives)
(HERE/'small.json').write_text(json.dumps(dict(rows=rows,examples=representatives),separators=(',',':'))+'\n')
