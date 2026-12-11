"""Prioritise the two extensions, outsider placements, then exact decisions for the old placement."""
from argparse import ArgumentParser
from datetime import datetime,timezone
from pathlib import Path
from tempfile import TemporaryDirectory
from decision import solve
from model import HERE,PREV,cases,read,rebuild,save

def queue(a):
    summary=read(PREV/'geometry/classification.json.gz')
    eligible=next(r['ids'] for r in summary['extensions'] if r['added_to_12'] and r['added_to_35'])
    if a.ids:
        return [(a.ids,a.extra,level) for level in a.minimum]
    if a.schedule=='joint':
        return [(eligible,[42,193],192),([378],[42],192),([383],[42],192),
                (eligible,[193],192)]
    if a.schedule=='lower':
        return [(ids,extension,level) for level in a.minimum for ids,extension in
                [([383],[42]),([378],[42]),(eligible,[42,193])]]
    if a.schedule=='near':
        return [([i],[42,193],level) for level in a.minimum for i in [410,690,186,356]]
    if a.schedule=='attain':
        return [([410],[42,193],184),([690],[42,193],184),([383],[42],182),
                ([410],[42,193],179),([690],[42,193],179),([383],[42],178)]
    return [(group,extra,level) for level in a.minimum for extra in ([42,193],[193])
            for group in cases(eligible)]

def covered(results,ids,extra,minimum,repair):
    done=set()
    for r in results:
        previous=r['maximum_archive_far_omissions']
        if (r['extensions']==extra and r['status']=='excluded' and r['minimum']<=minimum
                and (previous is None or (repair is not None and previous>=repair))):
            done.update(r['ids'])
    return [i for i in ids if i not in done]

def main():
    ap=ArgumentParser()
    ap.add_argument('--schedule',choices=['joint','groups','lower','near','attain'],default='joint')
    ap.add_argument('--ids',nargs='+',type=int)
    ap.add_argument('--extra',nargs='*',type=int,default=[])
    ap.add_argument('--minimum',nargs='+',type=int,default=[192])
    ap.add_argument('--seconds',type=float,default=8)
    ap.add_argument('--until',required=True)
    ap.add_argument('--seed',type=int,default=332)
    ap.add_argument('--repair',type=int)
    ap.add_argument('--square',action='store_true')
    ap.add_argument('--no-proofs',action='store_true')
    ap.add_argument('--proof-mb',type=float,default=48)
    a=ap.parse_args()
    ledger=HERE/'results.json'
    results=read(ledger) if ledger.exists() else []
    tasks=queue(a)
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        checker=None if a.no_proofs else rebuild.masks.compilers(work)
        for ids,extra,level in tasks:
            if datetime.now(timezone.utc).strftime('%H:%M:%S')>=a.until:
                break
            ids=covered(results,ids,extra,level,a.repair)
            if not ids:
                continue
            if any(r['status']=='witness' and r['edges']>=level and r['extensions']==extra
                   and r['long_index'] in ids and a.repair is None for r in results):
                continue
            size=sum(p.stat().st_size for p in (HERE/'proofs').glob('*.gz'))
            if checker and size>a.proof_mb*1000000:
                break
            prerequisites={}
            if a.square:
                for r in results:
                    if (r['extensions']==[42,193] and r['status']=='excluded' and
                            r['minimum']<=level and r['maximum_archive_far_omissions'] is None):
                        for i in set(ids)&set(r['ids']):
                            prerequisites[i]=r['cnf_sha256']
                assert set(prerequisites)==set(ids)
            print('starting',len(ids),ids[0],extra,level,flush=True)
            result=solve(ids,extra,level,a.seconds,a.seed,work,checker,a.repair,a.square)
            if a.square:
                result['extended_prerequisite_digests']=prerequisites
            results.append(result)
            save(ledger,results)
            print(result['status'],result.get('edges',''),result.get('compressed_bytes',''),flush=True)
            if result.get('edges',0)>=192:
                break

if __name__=='__main__':
    main()
