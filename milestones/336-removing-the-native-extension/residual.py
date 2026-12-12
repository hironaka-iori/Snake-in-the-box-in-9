"""Search the exceptional square pattern with the native site 42 absent."""
from argparse import ArgumentParser
from datetime import datetime,timezone
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parent
sys.path.insert(0,str(M/'334-rebuilding-all-long-returns'))
from search import catalogue, decision, partition, read, save, rebuild, dynamic_cut
import endpoints
from model import encode


def plans(width):
    for (extra,ends),indices in sorted(endpoints.classes().items(),reverse=True):
        assert extra[0]==42
        for k in range(0,len(indices),width):
            yield list(extra[1:]),list(ends),indices[k:k+width]
    # Round 332 already excludes all 24 cores with 193 and no singleton.
    inherited=read(HERE/'geometry/inherited.json')['unextended_bare_ids']
    assert len(set(inherited))==40
    for group in partition(sorted(set(range(858))-set(inherited)),width):
        yield [],[],group


def residual(candidates,minimum,*,ends):
    if ends:
        form,x,selectors,info=endpoints.pinned(candidates,minimum,ends=ends)
    else:
        form,x,selectors,info=encode(candidates,minimum)
    decision.add_square_residual(form,x,candidates)
    info['square_at_34']=True
    return form,x,selectors,info


def formula(row,cnf):
    rows=catalogue(row['ids'],row['extensions'])
    f,x,selectors,_=residual(rows,row['minimum'],ends=row.get('native_endpoints',[]))
    for ring in row['cycle_cuts']:
        dynamic_cut(f,x,rows,selectors,ring)
    assert f.save(cnf)==row['cnf_sha256']


def main():
    parser=ArgumentParser()
    parser.add_argument('--until',required=True)
    parser.add_argument('--width',type=int,default=14)
    parser.add_argument('--seconds',type=int,default=40)
    parser.add_argument('--seed',type=int,default=336)
    parser.add_argument('--long',type=int,nargs='+')
    parser.add_argument('--bank',choices=['all','bare','ends'],default='all')
    args=parser.parse_args()
    ledger=HERE/'results.json'
    records=read(ledger) if ledger.exists() else []
    decision.HERE=endpoints.HERE=HERE
    if any(r['status']=='witness' for r in records):
        return
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=rebuild.masks.compilers(work)
        for extra,ends,batch in plans(args.width):
            if args.bank=='bare' and ends or args.bank=='ends' and not ends:
                continue
            if datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
                break
            done={i for r in records if r['status']=='excluded' and r['extensions']==extra
                  and r.get('native_endpoints',[])==ends for i in r['ids']}
            ids=[i for i in batch if i not in done and (args.long is None or i in args.long)]
            if not ids:
                continue
            print(extra,ends,ids,flush=True)
            decision.encode=partial(residual,ends=ends)
            row=decision.solve(ids,extra,192-len(ends),args.seconds,args.seed,work,tools)
            row['square_residual']=True
            if row['status']=='witness' and ends:
                endpoints.extend(row,ends)
            records.append(row)
            save(ledger,records)
            print(row['status'],row.get('compressed_bytes'),flush=True)
            if row['status']=='witness':
                return


if __name__=='__main__':
    main()
