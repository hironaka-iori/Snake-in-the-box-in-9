"""Search the 348 longer-return placements with the unique 13-edge short arm."""
from argparse import ArgumentParser
from collections import defaultdict
from datetime import datetime, timezone
import gzip
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from decision import BEFORE, HERE, ITERATIONS, decision, rebuild, save
from replay import stored_masks


def catalogue():
    data=json.loads(gzip.decompress((ITERATIONS/'records-any.json.gz').read_bytes()))
    source=json.loads((BEFORE/'longer-short-families.json').read_bytes())
    short_path=source['short']
    short=frozenset(short_path)
    fixed=frozenset(v for k,p in data['root_native_runs'].items()
                    if int(k) not in data['movable_runs'] for v in p)
    records={}
    for i,(long,_) in enumerate(stored_masks(data)):
        if long in records:
            continue
        long_tips={v for v in long if sum((v^(1<<b)) in long for b in range(8))==1}
        assert len(long_tips)==2
        ports=frozenset(long_tips|{short_path[0],short_path[-1]})
        records[long]=dict(id=i,native=fixed|long|short,moving=long|short,short=short,ports=ports)
    assert len(records)==348
    old={source['original_long_representative'],*source['groups']['one']}
    assert {r['id'] for r in records.values()}==old|set(source['groups']['further'])
    return list(records.values()),old


def campaign(a):
    rows,known=catalogue()
    here=HERE/'results.json'
    ledger=json.loads(here.read_bytes()) if here.exists() else []
    covered=set(known if a.minimum>=192 else [])
    for case in ledger:
        if case['status']=='excluded' and case['minimum']<=a.minimum and case['colour'] is None:
            covered.update(case['ids'])
    active=[r for r in rows if r['id'] not in covered]
    groups=defaultdict(list)
    for row in active:
        groups[tuple(sorted(row['ports']))].append(row)
    if a.compartment:
        plan=[rows]
    elif a.ids:
        plan=[[r for r in active if r['id'] in a.ids]]
    elif a.all:
        plan=[active]
    elif a.medium:
        plan=sorted((g for g in groups.values() if 2<=len(g)<=8),
                    key=lambda g:(len(set.union(*(set(r['native']) for r in g)))-
                                  len(set.intersection(*(set(r['native']) for r in g))),-len(g),g[0]['id']))
    else:
        plan=sorted(groups.values(),key=lambda g:((-1 if a.large else 1)*len(g),g[0]['id']))
    options=SimpleNamespace(family='records-any',minimum=a.minimum,seconds=a.seconds,
                            seed=a.seed,component_cuts=True,compartment=a.compartment)
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        checkers=rebuild.masks.compilers(work)
        for selected in plan:
            if not selected:
                continue
            if datetime.now(timezone.utc).strftime('%H:%M:%S')>=a.until:
                break
            total=sum(p.stat().st_size for p in (HERE/'proofs').glob('*.gz'))
            if total>=a.proof_mb*1000000:
                break
            print('starting',selected[0]['id'],len(selected),flush=True)
            result=decision(selected,options,None,work,checkers)
            ledger.append(result)
            save(here,ledger)
            print(result['status'],result.get('edges',''),flush=True)
            if result['status']=='witness':
                break


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--minimum',type=int,default=192)
    ap.add_argument('--ids',nargs='+',type=int)
    ap.add_argument('--all',action='store_true')
    ap.add_argument('--large',action='store_true')
    ap.add_argument('--medium',action='store_true')
    ap.add_argument('--compartment',action='store_true')
    ap.add_argument('--seconds',type=float,default=5)
    ap.add_argument('--seed',type=int,default=33021)
    ap.add_argument('--until',default='23:59:59')
    ap.add_argument('--proof-mb',type=float,default=48)
    campaign(ap.parse_args())
