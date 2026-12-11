"""Construct double returns after releasing a donor tip; optimise all opposite sites."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
PREV = HERE.parent/'326-rebuilding-two-connectors'
sys.path.insert(0,str(PREV))
from decisions import G, encode, forbid, interval, read, save, short_cycles

def calculate(runs, target, colour, pins, seed, seconds, work):
    native = set().union(*runs)
    f, selected = encode(runs,target,colour)
    for ret in runs[1:]:
        if len(ret)>=3:
            for ring in short_cycles(runs[0],ret):
                if all(v<256 or v-256 in selected for v in ring):
                    forbid(f,selected,ring,native)
    for u in pins:
        f.clauses.append([selected[u]])
    deadline = monotonic()+seconds
    cuts = 0
    while True:
        cnf = work/'joint.cnf'
        f.save(cnf)
        try:
            out = subprocess.run([str(G.SOLVER),'-q',f'--seed={seed}',str(cnf)],capture_output=True,
                                 timeout=max(.005,deadline-monotonic()))
        except subprocess.TimeoutExpired:
            return 'open',None,cuts
        if out.returncode==20:
            return 'unarchived-infeasible',None,cuts
        if out.returncode!=10:
            raise RuntimeError((out.returncode,out.stderr))
        vals = {int(x) for line in out.stdout.splitlines() if line.startswith(b'v ') for x in line.split()[1:]}
        path,cycles = interval.walk(native | {v+256 for v,x in selected.items() if x in vals})
        if not cycles:
            assert len(path)-1>=target and len(set(path))==len(path)
            assert all(((x^path[j]).bit_count()==1)==(j==i+1)
                       for i,x in enumerate(path) for j in range(i+1,len(path)))
            return 'witness',path,cuts
        for ring in cycles:
            forbid(f,selected,ring,native)
        cuts+=len(cycles)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--seed',type=int,default=327)
    ap.add_argument('--budget',type=int,default=95)
    ap.add_argument('--seconds',type=float,default=2.7)
    ap.add_argument('--start',type=int,default=178)
    ap.add_argument('--offset',type=int,default=0)
    ap.add_argument('--cases',nargs='+',type=int)
    args=ap.parse_args()
    rng=random.Random(args.seed)
    rows=read(PREV/'geometry/shortened.json')[str(args.offset)]['cases']
    eligible=[i for i,row in enumerate(rows) if not row['restores_89']]
    if args.cases:
        eligible=[i for i in eligible if i in args.cases]
    parents=[read(p)['vertices'] for p in sorted(PREV.glob('witness*.json'))]
    templates=list({tuple(sorted(v-256 for v in p if v>=256)) for p in parents})
    templates.sort()
    # The aligned 94-edge opposite partners of the five original record arms.
    other_donors=read(HERE/'partners.json')
    templates.extend(tuple(p) for p in other_donors)
    ledger=[]
    witnesses={}
    best=args.start-1
    for p in sorted(HERE.glob('witness-*.json')):
        r=read(p)
        if r['offset']==args.offset:
            witnesses.setdefault(r['case'],[]).append(r['vertices'])
            best=max(best,r['edges'])
    until=monotonic()+args.budget
    with TemporaryDirectory() as tmp:
        rounds=0
        while monotonic()<until:
            indices=eligible.copy()
            rng.shuffle(indices)
            for i in indices:
                if monotonic()>=until:
                    break
                r=rows[i]
                runs=[r['arm'],*r['other_native_runs']]
                native=set().union(*runs)
                personal=witnesses.get(i,[])
                if personal and rng.randrange(4):
                    template=[v-256 for v in rng.choice(personal) if v>=256]
                else:
                    template=rng.choice(templates)
                free=sorted(set(template)-native)
                count=rng.choice([0,3,5,8,12,16,21] if not personal else [6,11,14,18,23,29])
                pins=sorted(rng.sample(free,min(count,len(free))))
                target = max(args.start,best+1-rng.randrange(3)) if personal else args.start
                colour=rng.randrange(2) if target%2==0 else 0
                seed=rng.randrange(2**29)
                status,path,cuts=calculate(runs,target,colour,pins,seed,min(args.seconds,max(.1,until-monotonic())),Path(tmp))
                result=dict(offset=args.offset,case=i,target=target,colour=colour,pins=pins,seed=seed,
                            status=status,cycle_cuts=cuts)
                if path:
                    edges=len(path)-1
                    witnesses.setdefault(i,[]).append(path)
                    key=sha256(','.join(map(str,path)).encode()).hexdigest()[:12]
                    file=f'witness-{edges}-{key}.json'
                    save(HERE/file,dict(edges=edges,vertices=path,offset=args.offset,case=i,
                          facet_runs=[len(list(g))-1 for _,g in groupby(path,lambda v:v>>8)]))
                    result.update(edges=edges,file=file)
                    if edges>best:
                        best=edges
                        print('record',i,edges,flush=True)
                ledger.append(result)
                save(HERE/f'construction-{args.seed}.json',ledger)
                if best>=192:
                    return
            rounds+=1
    print(rounds,Counter(r['status'] for r in ledger),best,flush=True)

if __name__=='__main__':
    main()
