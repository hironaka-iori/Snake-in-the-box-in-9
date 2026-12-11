"""Optimise both arbitrary-length native returns near selected aligned far supports."""
from argparse import ArgumentParser
from datetime import datetime,timezone
from hashlib import sha256
from pathlib import Path
from time import monotonic,sleep
import json
import subprocess
import sys
from placements import HERE,M,PRIOR,read
from defects import graph
from exact import order,shape
from rank import labels


PLAN=[
    (507,[42]),(564,[42]),(596,[42]),(507,[]),(564,[]),(596,[]),
    (594,[42]),(595,[42]),(594,[]),(595,[]),
    (522,[42,193]),(655,[42,193]),(522,[193]),(655,[193]),
    (509,[42]),(511,[42]),(513,[42]),(547,[42]),(562,[42]),
    (601,[42]),(642,[42]),(648,[42]),(649,[42]),(650,[42]),(629,[42])]


def worker(args):
    sys.path.insert(0,str(PRIOR))
    from nearby import engine,solve
    exe,digest=engine()
    choices=read(HERE/'far-alignments.json.gz')
    previous=read(PRIOR/'census.json')
    a,b=previous['fixed']
    reg=[r['sites'] for r in previous['regions']]
    bank={shape(r['vertex_sequence']):i for i,r in enumerate(read(M.parent/'work/bank9.json'))}
    entries=[]
    dest=HERE/f'campaign-{args.label}.json'
    if dest.exists():
        entries=read(dest)
    completed={(r['far_id'],tuple(r['extra']),r['losses'],r['gains'])
               for r in entries if r['status']=='complete'}
    plan=PLAN
    if args.strict_priority:
        plan=[PLAN[i] for i in (0,1,2,3,10,11,6,12,13,4)]
    if args.only_507:
        plan=[(507,[42])]
    until=datetime.strptime(args.until,'%H:%M:%S').time()
    for j,plus in plan:
        if (j,tuple(plus),args.losses,args.gains) in completed:continue
        now=datetime.now(timezone.utc)
        left=(datetime.combine(now.date(),until,timezone.utc)-now).total_seconds()
        if left<2:break
        fixed=[([42] if 42 in plus else [])+a,([193] if 193 in plus else [])+b]
        forbidden={w for v in plus for w in [v]+[v^(1<<i) for i in range(8)]}
        parts=fixed+[[u for u in r if u not in forbidden] for r in reg]
        raw=set(labels(int(choices[j]['far_hex'],16)))
        dead=raw&set(fixed[0][1:-1]+fixed[1][1:-1])
        row=dict(far_id=j,extra=plus,losses=args.losses,gains=args.gains,
                 compulsory_fixed_mirrors=sorted(v+256 for v in dead),source_sha256=digest)
        if len(dead)>args.losses:
            row.update(status='complete',maximum=-1,examined_far_sets=0,witnesses=[])
        else:
            started=monotonic()
            try:
                info,models=solve(exe,parts,raw-dead,args.losses-len(dead),args.gains,188,
                                  min(args.seconds,left-.7))
            except subprocess.TimeoutExpired:
                row.update(status='open',elapsed_seconds=round(monotonic()-started,3))
            else:
                witnesses=[]
                for p in models:
                    assert set(order(graph(set(p))[0]))==set(p)
                    F={v-256 for v in p if v>=256}
                    assert len(raw-F)<=args.losses and len(F-raw)<=args.gains
                    h=sha256(','.join(map(str,p)).encode()).hexdigest()[:12]
                    name=f'bounded-witness-{len(p)-1}-{h}.json'
                    if not (HERE/name).exists():
                        (HERE/name).write_text(json.dumps(dict(edges=len(p)-1,vertices=p,
                                     equal_archive_record=bank.get(shape(p)),
                                     all_pairs=len(p)*(len(p)-1)//2),separators=(',',':'))+'\n')
                    witnesses.append(name)
                row.update(status='complete',elapsed_seconds=round(monotonic()-started,3),**info,witnesses=witnesses)
                print(j,plus,info['maximum'],info['examined_far_sets'],flush=True)
        entries.append(row)
        dest.write_text(json.dumps(entries,indent=1)+'\n')
        if row.get('maximum',0)>=192:break


if __name__=='__main__':
    cli=ArgumentParser()
    cli.add_argument('--label',required=True)
    cli.add_argument('--losses',type=int,required=True)
    cli.add_argument('--gains',type=int,required=True)
    cli.add_argument('--seconds',type=float,default=12)
    cli.add_argument('--until',required=True)
    cli.add_argument('--strict-priority',action='store_true')
    cli.add_argument('--only-507',action='store_true')
    cli.add_argument('--worker',action='store_true')
    args=cli.parse_args()
    if args.worker:
        worker(args)
    else:
        sys.path.insert(0,str(M/'242-seed-trade-construction'))
        from guarded import memory_limit,run,snapshot
        memory_limit(256)
        attempts=0
        while True:
            state=snapshot()
            if not state['errors'] and not state['processes'] and state['free_bytes']>=1024**3:break
            if datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
                raise SystemExit(f'Prior to start: {state}')
            attempts+=1
            sleep(.5)
        stamp=datetime.now(timezone.utc).strftime('%H%M%S%f')
        log=HERE/f'campaign-{args.label}-{stamp}.log'
        receipt=run([sys.executable,'-B',str(HERE/'campaign.py'),*sys.argv[1:],'--worker'],HERE,log,300)
        receipt['prior_gate_retries']=attempts
        log.with_suffix('.receipt.json').write_text(json.dumps(receipt,indent=1)+'\n')
        print(receipt)
