"""Reconstruct both bridges jointly and grow both opposite-facet tips."""
from collections import deque
from itertools import groupby
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import json
import os
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
M = HERE.parent
from decisions import ARM, read, save
CSC = Path(os.environ['WINDIR'])/'Microsoft.NET/Framework64/v4.0.30319/csc.exe'

N = [{v^(1<<i) for i in range(8)} for v in range(256)]
ALL = set(range(256))

def ball(vertices):
    return set(vertices).union(*(N[v] for v in vertices))

def rebuild(parts, rng):
    """Keep terminal fragments, discard every internal opposite connector."""
    runs = [p for p in parts if p[0]<256]
    segments = [[p[-1],q[0]] for p,q in zip(runs,runs[1:])]
    ends = []
    for p in (parts[0][::-1],parts[-1]):
        if p[0]<256:
            ends.append([])
        else:
            length = rng.choice((1,len(p),rng.randint(1,len(p))))
            ends.append([v-256 for v in p[:length]])
    fixed = set().union(*runs)
    occupied = ball(set().union(*ends))
    ports = set().union(*segments)
    order = list(range(len(segments)))
    rng.shuffle(order)
    bridges = {}
    for i in order:
        a,b = segments[i]
        free = (ALL-fixed|{a,b}) - occupied - ball(ports-{a,b})
        if a not in free or b not in free:
            return
        if rng.random()<.65:
            others = sorted(free-{a,b})
            free.difference_update(rng.sample(others,rng.randint(0,len(others)//4)))
        parent = {a:None}
        queue = deque([a])
        axes = list(range(8))
        rng.shuffle(axes)
        while b not in parent and queue:
            v = queue.popleft()
            for axis in axes:
                w = v^(1<<axis)
                if w in free and w not in parent:
                    parent[w]=v
                    queue.append(w)
        if b not in parent:
            return
        bridge = []
        v = b
        while v is not None:
            bridge.append(v)
            v = parent[v]
        bridges[i] = bridge[::-1]
        occupied.update(ball(bridge))
    path = [256+v for v in ends[0][::-1]]
    for i,run in enumerate(runs):
        path.extend(run)
        path.extend(256+v for v in bridges.get(i,[]))
    path.extend(256+v for v in ends[1])
    return path

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=int,default=18)
    ap.add_argument('--batches',type=int,default=5)
    ap.add_argument('--seed',type=int,default=326)
    ap.add_argument('--width',type=int,default=255)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    audit = HERE/'audit'
    masks = read(audit/'native.json')['cases']
    orders = json.loads(gzip.decompress((audit/'orders.json.gz').read_bytes()))
    starts = []
    for row in orders:
        runs = [ARM,*masks[row['mask']]['extra_components']]
        if max(len(p) for p in runs[1:])>3:
            continue
        mapping = {(q[0],q[-1]):q for p in runs for q in (p,p[::-1])}
        pieces = [mapping[tuple(pair)] for pair in row['ordered_native_ends']]
        path = [256+pieces[0][0]] if row['opposite_start'] else []
        for i,run in enumerate(pieces):
            path.extend(run)
            path.extend(v+256 for v in row['opposite_connectors'].get(str(i),[]))
        if row['opposite_finish']:
            path.append(256+pieces[-1][-1])
        starts.append(path)
    baseline = read(M/'324-maximising-a-returning-arm/two-return-constructions.json')['59-0-89']['vertices']
    records = [baseline] + [read(p)['vertices'] for p in HERE.glob('witness*.json')
                            if max(len(list(g)) for k,g in groupby(read(p)['vertices'],lambda v:v>>8) if k==0)<=90]
    history = []
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        exe = base/'grow.exe'
        subprocess.run([str(CSC),'/nologo','/optimize+','/out:'+str(exe),
                        str(M/'323-return-at-91/construct/TwoEnds.cs')],check=True,capture_output=True)
        for batch in range(args.batches):
            pivot = max(records,key=len)
            seeds = [pivot,*rng.sample(starts, min(40,len(starts)))]
            for _ in range(180):
                parent = rng.choice(records if rng.randrange(4) else starts)
                parts = [list(g) for _,g in groupby(parent,lambda v:v>>8)]
                trial = rebuild(parts,rng)
                if trial:
                    seeds.append(trial)
            seeds = list(dict.fromkeys(map(tuple,seeds)))
            inp, out = base/'seeds.txt',base/'result.txt'
            inp.write_text(''.join(','.join(map(str,p))+'\n' for p in seeds),encoding='ascii')
            seed = rng.randrange(2**30)
            subprocess.run([str(exe),str(inp),str(out),str(args.width),str(args.seconds),str(seed)],
                           check=True,timeout=args.seconds+12)
            counts,line = out.read_text().splitlines()
            best = list(map(int,line.split(',')))
            assert len(best)==len(set(best)) and all(((v^best[j]).bit_count()==1)==(j==i+1)
                     for i,v in enumerate(best) for j in range(i+1,len(best)))
            records.append(best)
            edges = len(best)-1
            history.append(dict(batch=batch,starts=len(seeds),seed=seed,edges=edges,
                                counts=list(map(int,counts.split()))))
            if edges>len(baseline)-1:
                dest = HERE/f'witness-grow-{edges}.json'
                if not dest.exists():
                    save(dest,dict(edges=edges,vertices=best))
            save(HERE/f'growth-{args.seed}.json',history)
            print(batch,len(seeds),edges,flush=True)
            if edges>=192:
                break

if __name__=='__main__':
    main()
