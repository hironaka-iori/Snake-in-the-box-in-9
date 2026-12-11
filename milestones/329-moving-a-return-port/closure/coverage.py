"""Summarise only replayed exclusions in the labelled native families."""
import argparse
from collections import defaultdict
from hashlib import sha256
import gzip
from membership import HERE,ITERATIONS,family
import json

ledger=json.loads((HERE/'results.json').read_bytes())
rank=json.loads((ITERATIONS/'replay.json').read_bytes())
out={}
for label in ('near190-any','records-any'):
    excluded={}
    for target in (191,192):
        qsets=[set(),set()]
        for r in ledger:
            if r['family']!=label or r['status']!='excluded' or r['minimum']>target:
                continue
            assert 'VERIFIED UNSAT' in r['replay']
            ids={row['id'] for row in family(label,r['short'],r['ids'])}
            for q in (0,1):
                if r['colour'] is None or r['minimum']%2 or r['minimum']==target and r['colour']==q:
                    qsets[q].update(ids)
        excluded[target]=qsets[0]&qsets[1]
    bands={}
    states=json.loads(gzip.decompress((ITERATIONS/(label+'.json.gz')).read_bytes()))['states']
    for k,table in rank[label]['length_192_port_bounds'].items():
        levels=table['ids_by_minimum_drops']
        todo={d:sorted(set(ids)-excluded[192]) for d,ids in levels.items()}
        first=min((int(d) for d,ids in todo.items() if ids),default=None)
        groups=defaultdict(list)
        for d,ids in todo.items():
            for i in ids:
                groups[tuple(map(tuple,states[i]['ports']))].append((int(d),i))
        port_groups=[dict(ports=ports,ids=[i for _,i in sorted(items)],minimum_deletions=min(items)[0])
                     for ports,items in sorted(groups.items())]
        bands[k]=dict(first_open_deletion_lower_bound=first,open_port_groups=port_groups,
                      first_open_states=todo[str(first)] if first is not None else [],
                      all_open_by_deletion_bound={d:ids for d,ids in todo.items() if ids})
    out[label]=dict(excludes_191=sorted(excluded[191]),excludes_192=sorted(excluded[192]),
                    remaining_bands=bands)
(HERE/'coverage.json').write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='utf-8',newline='\n')
for label,t in out.items():
    print(label,len(t['excludes_192']),[(k,b['first_open_deletion_lower_bound'],b['first_open_states'])
                                        for k,b in t['remaining_bands'].items()])

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--checkpoint',action='store_true')
    args=ap.parse_args()
    if args.checkpoint:
        dest=HERE/'checkpoints'
        dest.mkdir(exist_ok=True)
        old={r['proof'] for f in dest.glob('*.json') for r in json.loads(f.read_bytes())}
        fresh=[r for r in ledger if r['status']=='excluded' and r['proof'] not in old]
        if fresh:
            payload=(json.dumps(fresh,separators=(',',':'))+'\n').encode('utf-8')
            name='certificates-'+sha256(payload).hexdigest()[:16]+'.json'
            (dest/name).write_bytes(payload)
            print(name,len(fresh),sum((HERE/'proofs'/r['proof']).stat().st_size for r in fresh))
