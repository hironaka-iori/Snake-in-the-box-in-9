"""Free the opposite facet simultaneously across a family of native returns."""
from argparse import ArgumentParser
from collections import defaultdict
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import sys

HERE = Path(__file__).resolve().parent
M = HERE.parent
sys.path.insert(0,str(M/'332-escaping-the-native-exchange-component/target'))
import decision
from model import read, save, catalogue, encode, dynamic_cut, rebuild, PREV

KNOWN = {378,383,408,563,565}


def selected(bank):
    g = read(PREV/'geometry/classification.json.gz')
    return [r['id'] for r in g['placements'] if
            (r['old_id'] is None)==(bank=='outside') and r['id'] not in KNOWN]


def partition(ids, width):
    # Prefer unions which make the fewest extra opposite sites available.
    labels = {r['id']:r for r in catalogue(ids,[42])}
    remaining = set(ids)
    while remaining:
        start = min(remaining)
        group = [start]
        remaining.remove(start)
        common = labels[start]['native'].copy()
        tips = set(labels[start]['pairs'][-1])
        while remaining and len(group)<width:
            def penalty(i):
                p = labels[i]
                differing = len(common-p['native'])
                new = len(set(p['pairs'][-1])-tips)
                return (differing+2*new, new, differing, i)
            i = min(remaining,key=penalty)
            group.append(i)
            common &= labels[i]['native']
            tips.update(labels[i]['pairs'][-1])
            remaining.remove(i)
        yield group


def main():
    ap=ArgumentParser()
    ap.add_argument('--bank',choices=['outside','old'],default='outside')
    ap.add_argument('--width',type=int,default=12)
    ap.add_argument('--batch',type=int,default=100)
    ap.add_argument('--ids',nargs='+',type=int)
    ap.add_argument('--seconds',type=int,default=28)
    ap.add_argument('--until',required=True)
    ap.add_argument('--seed',type=int,default=334)
    ap.add_argument('--level',type=int,default=192)
    ap.add_argument('--find',action='store_true')
    ap.add_argument('--offset',type=int,default=0)
    args=ap.parse_args()
    ledger=HERE/'decisions.json'
    decision.HERE=HERE
    records=read(ledger) if ledger.exists() else []
    if any(r.get('edges',0)>=192 for r in records):
        return
    done={i for row in records if row['status']=='excluded' and row['minimum']<=args.level
          for i in row['ids']}
    ids=args.ids or selected(args.bank)
    plans=list(partition(sorted(set(ids)-done),args.width))
    plans=plans[args.offset:]+plans[:args.offset]
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=None if args.find else rebuild.masks.compilers(work)
        for group in plans[:args.batch]:
            if datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
                break
            start=monotonic()
            print(group,args.level,flush=True)
            row=decision.solve(group,[42],args.level,args.seconds,args.seed,work,tools)
            row['elapsed']=round(monotonic()-start,3)
            records.append(row)
            save(ledger,records)
            print(row['status'],row.get('edges'),row.get('compressed_bytes'),row['elapsed'],flush=True)
            if row.get('edges',0)>=192:
                break


if __name__=='__main__':
    main()
