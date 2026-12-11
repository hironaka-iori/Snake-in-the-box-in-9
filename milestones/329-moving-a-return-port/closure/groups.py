"""Decide one lower-bound level for the 191-derived configurations, grouped by equal return tips."""
from argparse import ArgumentParser
from collections import defaultdict
from datetime import datetime,timezone
import gzip
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from solve import HERE,ITERATIONS,decision,family,read,rebuild,save

ap=ArgumentParser()
ap.add_argument('level',help='A minimum far-deletion level, or all levels together')
ap.add_argument('--seconds',type=int,default=15)
ap.add_argument('--until',required=True)
ap.add_argument('--seed',type=int,default=329)
ap.add_argument('--kind',choices=['both_tip_pairs','both_supports'],default='both_tip_pairs')
ap.add_argument('--priority-ids',nargs='+',type=int,default=[])
args=ap.parse_args()
args.family,args.short,args.minimum,args.component_cuts='records-any','all',192,True
ledger=HERE/'results.json'
results=read(ledger)
ranks=read(ITERATIONS/'replay.json')[args.family]['length_192_port_bounds'][args.kind]
levels=ranks['ids_by_minimum_drops']
cost={i:int(k) for k,group in levels.items() for i in group}
ids=sorted(cost) if args.level=='all' else levels[args.level]
states=json.loads(gzip.decompress((ITERATIONS/'records-any.json.gz').read_bytes()))['states']
covered=[set(),set()]
for r in results:
    if r['family']!=args.family or r['status']!='excluded' or r['minimum']>args.minimum:
        continue
    assert 'VERIFIED UNSAT' in r['replay']
    old_ids=set(r['ids']) if r['ids'] is not None else {s['id'] for s in family(r['family'],r['short'])}
    for q in (0,1):
        if r['minimum']%2 or r['colour'] is None or r['colour']==q:
            covered[q].update(old_ids)
complete=covered[0]&covered[1]
groups=defaultdict(list)
for i in ids:
    if i in complete:
        continue
    groups[tuple(map(tuple,states[i]['ports']))].append(i)
until=datetime.combine(datetime.now(timezone.utc).date(),datetime.strptime(args.until,'%H:%M:%S').time(),
                        tzinfo=timezone.utc)
with TemporaryDirectory() as tmp:
    scratch=Path(tmp)
    tools=rebuild.masks.compilers(scratch)
    def priority(item):
        ids=item[1]
        preferred=not set(args.priority_ids).intersection(ids)
        if args.level=='all':
            return (preferred,len(ids),-min(cost[i] for i in ids),ids)
        return (preferred,-len(ids),0,ids)
    for _,group in sorted(groups.items(),key=priority):
        if (until-datetime.now(timezone.utc)).total_seconds()<args.seconds+17:
            break
        args.ids=group
        r=decision(args,None,scratch,tools)
        results.append(r)
        save(ledger,results)
        print(group,r['status'],r.get('edges',''),flush=True)
        if r.get('edges',0)>=192:
            break
