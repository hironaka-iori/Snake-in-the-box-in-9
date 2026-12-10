"""Prove or realise longer minimal spans, in order of donor-window priority."""
from argparse import ArgumentParser
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'322-shortening-the-retained-arm/windows'))
import return_search
from windows import read, rebuild, save


def main(args):
    geometry=read(HERE.parent/'native/minimal-candidates.json')
    return_search.HERE=HERE
    (HERE/'proofs').mkdir(exist_ok=True)
    dest=HERE/'minimal-decisions.json'
    completed=read(dest) if dest.exists() else {}
    facets=read(HERE.parent/'native/geometry-91.json')['windows']
    base=read(HERE.parent/'native/decisions-91.json')
    done=Counter(r['mask'] for r in base.values() if r['status'] in ('excluded','parity'))
    groups={w:{h for h,r in geometry.items() if w in r['windows']} for w in facets}
    chosen=[]
    while groups:
        def cost(w):
            priority=args.priority.index(w) if w in args.priority else len(args.priority)
            missing=sum(done[h]<2 for h in facets[w]['masks'])
            work=sum(len(geometry[h]['cases']) for h in groups[w] if h not in chosen)
            return priority,missing,work,w
        w=min(groups,key=cost)
        chosen.extend(sorted(groups.pop(w)-set(chosen)))
    schedule=[(h,geometry[h]) for h in chosen]
    with TemporaryDirectory() as tmp:
        scratch=Path(tmp)
        binaries=rebuild.masks.compilers(scratch)
        for hid,mask in schedule:
            if args.only and not set(args.priority).intersection(mask['windows']):
                continue
            a,r=mask['run'],mask['returned']
            rings=return_search.short_cycles(a,r)
            for case in sorted(mask['cases'].values(),key=lambda c:(-c['target'],c['majority'])):
                n,q=case['target'],case['majority']
                key=f'{hid}-{n}-{q}'
                old=completed.get(key,{})
                if old.get('status') in ('witness','excluded'):
                    continue
                if old.get('status')=='open' and old['seconds']>=args.seconds and old['seed']==args.seed:
                    continue
                if datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
                    return
                result=return_search.decide(a,r,n,q,scratch,binaries,args.seconds,args.seed,rings,minimal=True)
                result.update(mask=hid,initial_bridge_cycles=rings)
                completed[key]=result
                # Guard interruptions may arrive between evidence checks.
                pending=dest.with_suffix('.tmp')
                save(pending,completed)
                pending.replace(dest)
                print(key,result['status'],flush=True)
                if result['status']=='witness':
                    return


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--priority',nargs='+',default=['59-5-91'])
    p.add_argument('--only',action='store_true')
    p.add_argument('--seconds',type=int,default=4)
    p.add_argument('--seed',type=int,default=7)
    p.add_argument('--until',required=True)
    main(p.parse_args())
