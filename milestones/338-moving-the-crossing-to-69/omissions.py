"""Exact local reconnection after forcing the new crossing 69 at each marked parent."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from hashlib import sha256
import json
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parent
PRIOR=M/'337-shortening-the-longer-return/geometry'
BANK=M/'334-rebuilding-all-long-returns/near'
sys.path.insert(0,str(BANK))
from repair import ALL_FAR,N,mask,may_add,vertices,valid_order,read


def classify(i,source,budget):
    p=read(BANK/f'witness-189-13-34-archive-{source}.json')['vertices']
    initial=read(PRIOR/f'proposed-{i}.json')['vertices']
    near={v for v in initial if v<256}
    far={v for v in p if v>=256}
    tips={v+256 for v in near if (N[v]&mask(near)).bit_count()==1}
    ports=tips-{292,298,389,457}
    assert len(near)==99 and len(far)==91 and len(ports)==4 and ports<=far
    conflict={v+256 for v in near}-tips
    assert far&conflict=={338,328}
    left,right=sorted(set(vertices(N[325]))&far)
    assert 341 in (left,right)
    # Exact disjoint partition by the first missing old neighbour of 325.
    totals=[]
    records=[]
    for removed,required in [({328,338,left},set()),({328,338,right},{left})]:
        keep=(far-removed)|near
        base=mask(keep)
        assert all((N[v]&base).bit_count()<=2 for v in keep)
        fresh=ALL_FAR&~mask(far|conflict)
        possible=mask(v for v in vertices(fresh) if may_add(v,base))
        # A deletion can change availability only within Hamming distance two.
        affected={v:(N[v]|mask(v^(1<<a)^(1<<b) for a in range(9) for b in range(a)))&
                    fresh&~possible for v in far-ports-removed-required}
        deficient=mask(v for v in keep if (N[v]&base).bit_count()<2)
        for k in range(budget-2):
            counts=Counter()
            for gone in combinations(sorted(affected),k):
                counts['cases']+=1
                deleted=mask(gone)
                old=base^deleted
                exposed=deficient
                change=0
                for v in gone:
                    change|=affected[v]
                    exposed|=N[v]
                free=possible|mask(x for x in vertices(change) if may_add(x,old))
                # A retained vertex with too few available neighbours must be a global end.
                ends=0
                for u in vertices(exposed&old):
                    d=(N[u]&(free|old)).bit_count()
                    if d==0:
                        ends=3
                        break
                    if d==1:
                        ends+=1
                        if ends>2:break
                if ends>2:
                    counts['forced_ends']+=1
                    continue
                extra=free
                while True:
                    counts['subsets']+=1
                    path=valid_order(old|extra)
                    if path:
                        counts['paths']+=1
                        length=len(path)-1
                        key=sha256(','.join(map(str,path)).encode()).hexdigest()[:12]
                        filename=f'witness-{length}-{key}.json'
                        if not (HERE/filename).exists():
                            (HERE/filename).write_text(json.dumps(dict(vertices=path,
                                long_index=i,edges=length,extensions=[42]),separators=(',',':'))+'\n')
                        records.append(dict(file=filename,edges=length,omitted=sorted(removed|set(gone)),
                                            inserted=list(vertices(extra))))
                    if not extra:break
                    extra=(extra-1)&free
            totals.append(dict(must_delete=sorted(removed),must_keep=sorted(required),k=k,**counts))
    return dict(index34=i,parent=source,budget=budget,partition=totals,paths=records)


if __name__=='__main__':
    results=[]
    for i,seed in [(1695,245),(2159,1227)]:
        r=classify(i,seed,int(sys.argv[1]))
        results.append(r)
        print(i,sum(q['cases'] for q in r['partition']),Counter(x['edges'] for x in r['paths']),flush=True)
    (HERE/'omissions.json').write_text(json.dumps(results,indent=1)+'\n')
