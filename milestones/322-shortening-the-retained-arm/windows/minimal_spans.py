"""Check the remaining minimal spans beyond 192 for a specified native geometry."""
from argparse import ArgumentParser
from datetime import datetime, timezone
from tempfile import TemporaryDirectory
from pathlib import Path
from return_census import geometries
from return_search import decide, short_cycles
from windows import HERE, read, rebuild, save


def main(args):
    dest=HERE/'minimal-spans.json'
    ledger=read(dest) if dest.exists() else {}
    with TemporaryDirectory() as tmp:
        work=Path(tmp);native=rebuild.masks.compilers(work)
        for ident,mask in geometries().items():
            if args.window and not set(args.window).intersection(mask['representatives']):
                continue
            run,ret=mask['run'],mask['returned']
            p=run[0].bit_count()%2
            assert p==run[-1].bit_count()%2
            r=len(ret)-1
            rows=ledger.setdefault(ident,dict(representatives=mask['representatives'],run=run,returned=ret,cases={}))
            bridges=short_cycles(run,ret)
            rows['initial_bridge_cycles']=bridges
            for m in range(98-r,99):
                # 92+r+3+m > 192; m<=98 by the dimension-eight bound.
                if all((p^(v.bit_count()%2))!=m%2 for v in (ret[0],ret[-1])):
                    continue
                target=92+r+3+m
                if target<=192:raise ValueError(target)
                case=str(m)
                if rows['cases'].get(case,{}).get('status') in ('excluded','witness'):continue
                if args.deadline and datetime.now(timezone.utc).isoformat()[11:19]>=args.deadline:
                    save(dest,ledger);return
                parity=p if target%2==0 else 0
                out=decide(run,ret,target,parity,work,native,args.seconds,7,bridges,minimal=True)
                rows['cases'][case]=out;save(dest,ledger)
                print(mask['representatives'],m,target,out['status'],flush=True)
                if out['status']=='witness':return


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--window',nargs='*')
    ap.add_argument('--seconds',type=int,default=5)
    ap.add_argument('--deadline')
    main(ap.parse_args())
