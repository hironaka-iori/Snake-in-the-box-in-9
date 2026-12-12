"""Choose short returns independently, keeping the marked arms with native site 42."""
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
from argparse import ArgumentParser
from datetime import datetime, timezone
import sys

HERE = Path(__file__).resolve().parent
M = HERE.parent
PREVIOUS = M/'334-rebuilding-all-long-returns'
sys.path.insert(0,str(PREVIOUS/'near'))
from scan import short_twelves
sys.path.insert(0,str(M/'332-escaping-the-native-exchange-component/target'))
import decision
from model import N, PREV, read, save, rebuild, encode, dynamic_cut


@lru_cache(maxsize=1)
def inputs():
    census=read(PREV/'census.json')
    short=short_twelves(set(census['regions'][0]['sites']))
    long=read(PREV/'maximum-59.json.gz')
    a,b=census['fixed']
    return [42]+a,b,short,long


def choices(ids,extra):
    assert extra==[42]
    a,b,short,long=inputs()
    rows=[]
    for j in ids:
        i,k=divmod(j,len(short))
        # Project fixed paths onto three common pairs and one varying pair.
        paths=[a,b,long[i],short[k]]
        native=set().union(*paths)
        assert len(native)==99
        for path in paths:
            for n,v in enumerate(path):
                assert set(N[v])&native==set(path[max(0,n-1):n]+path[n+1:n+2])
        pairs=tuple(tuple(sorted((p[0],p[-1]))) for p in paths)
        rows.append(dict(id=j,long=i,short=k,native=native,pairs=pairs))
    return rows


def groups(longs,shorts,tip):
    _,_,paths,longer=inputs()
    buckets=defaultdict(list)
    if tip is None:
        for i in longs:
            buckets[i].append(i)
    else:
        for i,p in enumerate(longer):
            pair=(p[0],p[-1])
            if tip in pair:
                buckets[pair].append(i)
    for bucket in sorted(buckets.values(),key=len,reverse=True):
        for parity in (0,1):
            group=[11*i+k for i in bucket for k in shorts if paths[k][0].bit_count()%2==parity]
            if group:
                yield group


def main():
    ap=ArgumentParser()
    ap.add_argument('--long',type=int,nargs='+',default=[378,408,563,565])
    ap.add_argument('--tip',type=int,help='Select every longer return with this tip and group by its other tip')
    ap.add_argument('--short',type=int,nargs='+',default=list(range(11)))
    ap.add_argument('--levels',type=int,nargs='+',default=[192])
    ap.add_argument('--until',required=True)
    ap.add_argument('--seed',type=int,default=335)
    ap.add_argument('--seconds',type=float,default=35)
    ap.add_argument('--find',action='store_true')
    args=ap.parse_args()
    ledger=HERE/'results.json'
    records=read(ledger) if ledger.exists() else []
    decision.HERE=HERE
    decision.catalogue=choices
    if any(r.get('edges',0)>=192 for r in records):
        return
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        checker=None if args.find else rebuild.masks.compilers(work)
        for level in args.levels:
            for ids in groups(args.long,args.short,args.tip):
                if datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
                    return
                done={i for r in records if r['status']=='excluded' and
                      r['minimum']<=level for i in r['ids']}
                ids=[j for j in ids if j not in done]
                if not ids or any(r.get('long_index') in ids and r.get('edges',0)>=level
                                  for r in records):
                    continue
                print(level,[divmod(j,11) for j in ids],flush=True)
                row=decision.solve(ids,[42],level,args.seconds,args.seed,work,checker)
                row['long_and_short']=[list(divmod(j,11)) for j in ids]
                if row['status']=='witness':
                    file=HERE/row['file']
                    data=read(file)
                    i,k=divmod(row['long_index'],11)
                    data.update(long_index=i,short_index=k,choice_index=row['long_index'])
                    save(file,data)
                records.append(row)
                save(ledger,records)
                print(row['status'],row.get('edges'),row.get('compressed_bytes'),flush=True)
                if row.get('edges',0)>=192:
                    return


if __name__=='__main__':
    main()
