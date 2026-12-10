"""Descend from the established ceiling by excluding individual edge lengths."""
import argparse
from datetime import datetime, timezone
from pathlib import Path
from tempfile import TemporaryDirectory
from threshold import HERE, complete_window, pieces, read, rebuild, save
import return_search

parser = argparse.ArgumentParser()
parser.add_argument('--window', default='59-5-91')
parser.add_argument('--targets', type=int, nargs='+', required=True)
parser.add_argument('--seconds', type=float, default=4)
parser.add_argument('--until', required=True)
parser.add_argument('--seed', type=int, default=1)
parser.add_argument('--ports', action='store_true', help='separate the three crossing choices on the main run')
args = parser.parse_args()
return_search.HERE = HERE
(HERE/'proofs').mkdir(exist_ok=True)
maskset = complete_window(args.window)
dest = HERE/'exact-lengths.json'
ledger = read(dest) if dest.exists() else {}
original_encode = return_search.encode
with TemporaryDirectory() as folder:
    scratch = Path(folder)
    compiled = rebuild.masks.compilers(scratch)
    for length in args.targets:
        for mask,row in maskset.items():
            returned, = pieces(set(row['other']))
            rings = return_search.short_cycles(row['run'],returned)
            results = ledger.setdefault(mask,{})
            colours = [0] if length%2 else [0,1]
            groups = [(colour,port) for colour in colours for port in ([1,2,3] if args.ports else [0])]
            for colour,port in groups:
                key = f'{length}-{colour}' + (f'-port{port}' if port else '')
                if results.get(key,{}).get('status') in ('excluded','witness'):
                    continue
                if results.get(f'{length}-{colour}',{}).get('status')=='excluded':
                    continue
                now = datetime.now(timezone.utc)
                end = datetime.combine(now.date(), datetime.strptime(args.until,'%H:%M:%S').time(),
                                       tzinfo=timezone.utc)
                left = (end-now).total_seconds()
                if left < 2:
                    raise SystemExit
                def encoded(run, extra, target, q, cuts, initial):
                    cnf,far = original_encode(run,extra,target,q,cuts,initial)
                    if port:
                        for bit,v in [(1,run[0]),(2,run[-1])]:
                            cnf.clauses.append([far[v] if port&bit else -far[v]])
                    return cnf,far
                return_search.encode = encoded
                decision = return_search.decide(row['run'],returned,length,colour,scratch,compiled,
                                                min(left-1,args.seconds),args.seed,rings)
                decision['main_crossing_bits'] = port if port else None
                decision['initial_rings'] = rings
                results[key] = decision
                save(dest,ledger)
                print(mask,key,decision['status'],flush=True)
