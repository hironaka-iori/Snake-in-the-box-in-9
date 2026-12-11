"""Optimise around an incumbent by retaining a sampled subset of its far sites."""
from argparse import ArgumentParser, Namespace
from pathlib import Path
from tempfile import TemporaryDirectory
import random
from decisions import HERE, ARM, COMMON, VARIABLE, read, save, search

ap = ArgumentParser()
ap.add_argument('start')
ap.add_argument('--pair', type=int, default=0)
ap.add_argument('--extra', type=int, default=0)
ap.add_argument('--steps', type=int, default=65)
ap.add_argument('--seconds',type=float,default=2.5)
ap.add_argument('--seed',type=int,default=326)
args=ap.parse_args()
rng=random.Random(args.seed)
best=read(HERE/args.start)['vertices']
pool=[best]
steps=[]
with TemporaryDirectory() as folder:
    for i in range(args.steps):
        source = rng.choice(pool) if i%4==3 else best
        far = sorted({v-256 for v in source if v>=256}-set(ARM+COMMON+VARIABLE[args.pair]+[42]))
        count = rng.randrange(7, min(34,len(far))+1)
        pins = sorted(rng.sample(far,count))
        target = len(best) - (i%4==3)
        q = i%2
        job = Namespace(minimum=target,seconds=args.seconds,seed=rng.randrange(2**29),arm_port=0)
        row=search(job,args.pair,args.extra,q if target%2==0 else 0,Path(folder),None,pins)
        steps.append({k:row[k] for k in ('required_far','minimum','colour','status','seed','seconds','pair','singleton')})
        if row['status']=='witness':
            path=read(HERE/row['file'])['vertices']
            steps[-1].update(file=row['file'],edges=len(path)-1)
            pool=(pool+[path])[-8:]
            if len(path)>len(best):
                best=path
                print(i,len(path)-1,flush=True)
        save(HERE/f'improvements-{args.seed}.json',steps)
        if len(best)>192:
            break
