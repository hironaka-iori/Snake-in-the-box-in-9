"""Select both opposite-facet arms without prescribing their routes."""
import argparse
from datetime import datetime, timezone
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from geometry import HERE, PRIOR, pieces, read, save

sys.path.insert(0,str(PRIOR/'windows'))
import facets
import return_search
from windows import rebuild


def main(args):
    geometry=read(HERE/f'geometry-{args.edges}.json')
    source=geometry['masks']
    dest=HERE/f'decisions-{args.edges}.json'
    ledger=read(dest) if dest.exists() else {}
    facets.HERE=return_search.HERE=HERE
    ids=sorted(source,key=lambda h:('59-5-91' not in source[h]['windows'],
                                   min(len(geometry['windows'][w]['masks']) for w in source[h]['windows']),h))
    with TemporaryDirectory() as tmp:
        work=Path(tmp);native=rebuild.masks.compilers(work)
        for ident in ids:
            row=source[ident]
            if args.window and args.window not in row['windows']:continue
            run=row['run'];components=pieces(set(row['other']))
            for comp in components:
                if len(comp)<3:continue
                ends={comp[0],comp[-1]}
                charts=[c for c in row['ports'].values() if ends<=set(c['ports'])]
                if not charts:continue
                for q in (0,1):
                    key=f'{ident}-{comp[0]}-{comp[-1]}-{q}'
                    prior=ledger.get(key,{})
                    if prior.get('status') in ('excluded','witness','parity'):continue
                    if prior.get('status')=='open' and prior.get('seconds',0)>=args.seconds and prior.get('seed',1)==args.seed:continue
                    if not any(all(v.bit_count()%2==q for v in c['tips']) for c in charts):
                        decision=dict(status='parity',parity=q)
                    else:
                        if datetime.now(timezone.utc).time().isoformat()[:8]>=args.until:
                            print('deadline',flush=True);return
                        if len(components)==1:
                            rings=return_search.short_cycles(run,comp)
                            decision=return_search.decide(run,comp,192,q,work,native,args.seconds,args.seed,rings)
                            decision.update(encoder='return',rings=rings)
                        else:
                            mask=dict(run=run,occupied=sorted(run+row['other']))
                            decision=facets.solve(mask,q,work,native,args.seconds,[(v,True) for v in sorted(ends)],True)
                            decision.update(encoder='facet')
                    decision.update(mask=ident,returned=comp,colour=q)
                    ledger[key]=decision
                    save(dest,ledger)
                    print(row['windows'],key,decision['status'],flush=True)
                    if decision['status']=='witness':return


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--edges',type=int,default=91)
    parser.add_argument('--seconds',type=int,default=3)
    parser.add_argument('--seed',type=int,default=1)
    parser.add_argument('--until',default='12:36:35')
    parser.add_argument('--window')
    main(parser.parse_args())
