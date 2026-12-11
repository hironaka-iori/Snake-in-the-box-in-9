"""Decide the remaining fixed occupations serially, sharing certificate binaries."""
import argparse
from datetime import datetime, timezone
from tempfile import TemporaryDirectory
from pathlib import Path
from joint import HERE, decide, load_charts, read, rebuild, save

parser = argparse.ArgumentParser()
parser.add_argument('--minimum',type=int,default=191)
parser.add_argument('--seconds',type=int,default=8)
parser.add_argument('--seed',type=int,default=327)
parser.add_argument('--until',required=True)
parser.add_argument('--cases',nargs='+',type=int)
parser.add_argument('--chart-faces',action='store_true')
args = parser.parse_args()
args.offset,args.group,args.mirror,args.fixed = 0,'all',False,True
requested = args.cases
ledger = HERE/'results.json'
rows = read(ledger)
limit = datetime.combine(datetime.now(timezone.utc).date(),datetime.strptime(args.until,'%H:%M:%S').time(),
                         tzinfo=timezone.utc)
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    binaries = rebuild.masks.compilers(work)
    ids = sorted({r[0] for r in load_charts(0,'contact',requested)})
    for i in ids:
        for colour in ([0] if args.minimum%2 else [0,1]):
            covered = [r for r in rows if r['offset']==0 and r['status']=='excluded' and i in r['case_ids']]
            if any(r['minimum']<=args.minimum and (r['minimum']%2 or
                   r['minimum']==args.minimum and r['colour']==colour) for r in covered):
                continue
            if (limit-datetime.now(timezone.utc)).total_seconds()<args.seconds+22:
                break
            args.cases=[i]
            row=decide(args,colour,work,binaries)
            rows.append(row)
            save(ledger,rows)
            print(i,args.minimum,colour,row['status'],row.get('edges',''),flush=True)
            if row.get('edges',0)>=192:
                raise SystemExit()
