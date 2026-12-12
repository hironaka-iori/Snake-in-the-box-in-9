"""Optimise the number of missing opposite sites relative to each marked parent."""
from argparse import ArgumentParser
from datetime import datetime,timezone
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory
from crossing import HERE, rebuild34 as R

LOCAL=HERE/'distance'
PARENTS={1695:245,2159:1227}
BANK=HERE.parent/'334-rebuilding-all-long-returns/near'


def split(i):
    parent=PARENTS[i]
    p=R.read(BANK/f'witness-189-13-34-archive-{parent}.json')['vertices']
    assert len(p)==190 and len(set(p))==190
    assert all(((v^p[j]).bit_count()==1)==(j==k+1)
               for k,v in enumerate(p) for j in range(k+1,len(p)))
    far={v-256 for v in p if v>=256}
    assert len(far)==91
    return far


def near_parent(rows,minimum,*,limit):
    row,=rows
    f,x,selectors,info=R.encode(rows,minimum)
    far=split(row['id'])
    fixed=sorted(far-x.keys())
    f.at_most([-x[v] for v in sorted(far&x.keys())],limit-len(fixed))
    info.update(limit=limit,unavailable=[256+v for v in fixed],parent=PARENTS[row['id']])
    return f,x,selectors,info


def formula(row,cnf):
    rows=R.catalogue(row['ids'],[42])
    f,x,selectors,stats=near_parent(rows,row['minimum'],limit=row['limit'])
    assert all(tuple(row[k])==tuple(v) if k=='unavailable' else row[k]==v
               for k,v in stats.items() if k in ('limit','unavailable','parent'))
    for ring in row['cycle_cuts']:
        R.dynamic_cut(f,x,rows,selectors,ring)
    assert f.save(cnf)==row['cnf_sha256']


def main():
    ap=ArgumentParser()
    ap.add_argument('--until',required=True)
    ap.add_argument('--seconds',type=int,default=18)
    ap.add_argument('--limit',type=int,nargs='+',default=[9,10])
    ap.add_argument('--target',type=int)
    ap.add_argument('--ids',type=int,nargs='+',choices=list(PARENTS),default=list(PARENTS))
    args=ap.parse_args()
    LOCAL.mkdir(exist_ok=True)
    R.decision.HERE=LOCAL
    R.decision.catalogue=R.catalogue
    ledger=LOCAL/'results.json'
    records=R.read(ledger) if ledger.exists() else []
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        check=R.rebuild.masks.compilers(work)
        for limit in args.limit:
            threshold=args.target or (189-limit)
            R.decision.encode=partial(near_parent,limit=limit)
            for i in args.ids:
                if datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
                    return
                if any(r['ids']==[i] and r['status']!='open' and
                       (r['limit'],r['minimum'])==(limit,threshold) for r in records):
                    continue
                print(i,threshold,limit,flush=True)
                r=R.decision.solve([i],[42],threshold,args.seconds,338,work,check)
                if r['status']=='witness':
                    path=R.read(LOCAL/r['file'])['vertices']
                    far=split(i)
                    new={v-256 for v in path if v>=256}
                    r.update(omitted=sorted(v+256 for v in far-new),inserted=sorted(v+256 for v in new-far))
                    assert len(r['omitted'])<=limit
                    (HERE/r['file']).write_bytes((LOCAL/r['file']).read_bytes())
                records.append(r)
                R.save(ledger,records)
                print(r['status'],r.get('edges'),r.get('compressed_bytes'),flush=True)


if __name__=='__main__':
    main()
