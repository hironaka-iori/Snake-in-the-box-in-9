"""Rebuild the opposite facet around the unique 13-edge replacement and a moved longer return."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
from one_step import decide, rebuild
from short_arm import HERE, reconstruct, stored_masks, write
from replay import path_order
import gzip
import json

ap=ArgumentParser()
ap.add_argument('--seconds',type=float,default=9)
ap.add_argument('--seed',type=int,default=32974)
ap.add_argument('--groups',nargs='+',default=['one','further'])
ap.add_argument('--solve',action='store_true')
args=ap.parse_args()
args.minimum=192
data=json.loads(gzip.decompress((HERE/'geometry/iterations/records-any.json.gz').read_bytes()))
runs=reconstruct(data,73)
short=json.loads((HERE/'short-return-73.json').read_bytes())['groups']['13'][0]['vertices']
long=set(runs[2])
ids={}
for i,(support,_) in enumerate(stored_masks(data)):
    ids.setdefault(support,i)
choices={'one':[],'further':[]}
for support,i in ids.items():
    if support!=long:
        choices['one' if len(support-long)==1 else 'further'].append(i)
write(HERE/'longer-short-families.json',dict(short=short,starting_state=73,
     original_long_representative=ids[frozenset(long)],groups=choices))
if args.solve:
    result=[]
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        checkers=rebuild.masks.compilers(work)
        for key in args.groups:
            moves=[]
            for i in choices[key]:
                w=reconstruct(data,i)[2]
                tips=[256+v for v in (w[0],w[-1],short[0],short[-1])]
                moves.append(dict(run_index=1,replacement=list(w),far_ports=tips))
            row=dict(runs=[runs[0],runs[2],short,runs[6]],moves=moves)
            for q in (0,1):
                res=decide(row,args,q,work,checkers)
                result.append(dict(group=key,**res))
                write(HERE/'longer-short-decisions.json',result)
                print(key,len(moves),q,res['status'],res.get('edges'),flush=True)
                if res.get('edges',0)>=192:raise SystemExit
