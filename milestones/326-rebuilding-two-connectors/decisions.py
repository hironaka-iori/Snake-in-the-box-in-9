"""Choose all far-facet vertices jointly for a specified native return pair."""
import argparse
from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
M = HERE.parent
sys.path.insert(0, str(M/'324-maximising-a-returning-arm'))
from threshold import G, interval, read, rebuild, returns
from return_search import short_cycles

ARM = next(r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']
           if r['donor_index'] == 59)[:90]
VARIABLE = [[36,52,60], [52,60,56], [36,52,60,56]]
COMMON = [45,47,63]

def save(path, obj):
    tmp = path.with_suffix('.part')
    tmp.write_text(json.dumps(obj, separators=(',',':'))+'\n', encoding='utf8', newline='\n')
    tmp.replace(path)

def encode(runs, minimum, colour):
    native = set().union(*runs)
    f = G.Formula()
    inner = {v for run in runs for v in run[1:-1]}
    selected = {v:f.variable() for v in range(256) if v not in inner}
    tip = {v:f.variable() for v in selected}
    arm = runs[0]
    f.clauses.append([selected[arm[0]], selected[arm[-1]]])
    for run in runs[1:]:
        for end in sorted({run[0], run[-1]}):
            f.clauses.append([selected[end]])
    native_ends = [-selected[arm[0]], -selected[arm[-1]]]
    singleton_count = sum(len(run)==1 for run in runs)
    f.exactly(list(tip.values()) + native_ends, 2-singleton_count)
    for v,x in selected.items():
        neighbours = [selected[w] for w in interval.N[v][:8] if w in selected]
        cross = int(v in native)
        t = tip[v]
        f.clauses.append([-t,x])
        G.bounds(f,neighbours,1-cross,2-cross,[-x])
        G.bounds(f,neighbours,0,1-cross,[-t])
        G.bounds(f,neighbours,2-cross,len(neighbours),[-x,t])
    for q in (0,1):
        need = (minimum+1)//2 + int(minimum%2==0 and q==colour)
        need -= sum(v.bit_count()%2==q for v in native)
        side = [x for v,x in selected.items() if (1+v.bit_count())%2==q]
        f.at_most([-x for x in side], len(side)-need)
    G.face_bounds(f,selected)
    returns.face_four(f,selected,native)
    return f, selected

def forbid(f, selected, ring, native):
    assert set(ring) <= native | {v+256 for v in selected}
    assert all(len(set(interval.N[v]).intersection(ring))==2 for v in ring)
    f.clauses.append([-selected[v-256] for v in sorted(ring) if v>=256])

def search(args, pair, has_extra, colour, work, checkers, pins):
    runs = [ARM,COMMON,VARIABLE[pair]] + ([[42]] if has_extra else [])
    native = set().union(*runs)
    f, selected = encode(runs,args.minimum,colour)
    initial = sorted({tuple(r) for ret in runs[1:3] for r in short_cycles(ARM,ret)
                      if all(v<256 or v-256 in selected for v in r)})
    for r in initial:
        forbid(f,selected,r,native)
    for v in pins:
        f.clauses.append([selected[v]])
    row = dict(pair=pair,singleton=has_extra,minimum=args.minimum,colour=colour,
               initial_rings=initial,cycle_cuts=[],required_far=pins,seed=args.seed,seconds=args.seconds)
    if args.arm_port:
        for bit,v in enumerate((ARM[0],ARM[-1])):
            f.clauses.append([selected[v] if args.arm_port & (1<<bit) else -selected[v]])
    row['arm_port']=args.arm_port
    end = monotonic()+args.seconds
    while monotonic()<end:
        cnf, trace = work/'double.cnf', work/'raw.lrat'
        row['cnf_sha256'] = f.save(cnf)
        trace.unlink(missing_ok=True)
        cmd = [str(G.SOLVER),'-q',f'--seed={args.seed}']
        cmd += (['--lrat','--no-binary',str(cnf),str(trace)] if checkers else [str(cnf)])
        try:
            result = subprocess.run(cmd, capture_output=True, timeout=max(.01,end-monotonic()))
        except subprocess.TimeoutExpired:
            break
        if result.returncode==20:
            if not checkers:
                return dict(row,status='unarchived-infeasible')
            archive = rebuild.masks.p.joins.archive
            orig, spool, trimmed = work/'original.gz', work/'hints.bin', work/'short.lrat'
            archive(trace,orig)
            subprocess.run([str(checkers[1]),str(len(f.clauses)),str(orig),str(spool),str(trimmed)],
                           check=True,capture_output=True,timeout=90)
            dest = HERE/'proofs'/(row['cnf_sha256']+'.lrat.gz')
            dest.parent.mkdir(exist_ok=True)
            digest = archive(trimmed,dest)
            replay = rebuild.masks.p.check_proof(cnf,dest,checkers[0])
            return dict(row,status='excluded',proof=dest.name,raw_sha256=digest,replay=replay)
        if result.returncode != 10:
            raise RuntimeError((result.returncode,result.stderr[-400:]))
        values = {int(x) for line in result.stdout.splitlines() if line.startswith(b'v ') for x in line.split()[1:]}
        path, rings = interval.walk(native | {v+256 for v,x in selected.items() if x in values})
        if rings:
            for r in rings:
                forbid(f,selected,r,native)
            row['cycle_cuts'].extend(rings)
            continue
        assert len(path)-1 >= args.minimum and len(path)==len(set(path))
        assert all(((u^path[j]).bit_count()==1)==(j==i+1)
                   for i,u in enumerate(path) for j in range(i+1,len(path)))
        parts = [list(g) for _,g in groupby(path,lambda v:v>>8)]
        for ret in runs[1:3]:
            assert ret in parts[1:-1] or ret[::-1] in parts[1:-1]
        label = sha256(','.join(map(str,path)).encode('ascii')).hexdigest()[:12]
        dest = f'witness-{len(path)-1}-{pair}-{has_extra}-{label}.json'
        save(HERE/dest,dict(edges=len(path)-1,vertices=path,facet_runs=[len(p)-1 for p in parts]))
        return dict(row,status='witness',file=dest,edges=len(path)-1)
    return dict(row,status='open')

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('minimum',type=int)
    ap.add_argument('--pairs',nargs='+',type=int,default=[0,1])
    ap.add_argument('--singletons',nargs='+',type=int,default=[0,1])
    ap.add_argument('--seconds',type=float,default=5)
    ap.add_argument('--seed',type=int,default=326)
    ap.add_argument('--certify',action='store_true')
    ap.add_argument('--arm-port',type=int,default=0)
    ap.add_argument('--retain',type=int,default=0)
    ap.add_argument('--from-path')
    args = ap.parse_args()
    ledger = HERE/'decisions.json'
    rows = read(ledger) if ledger.exists() else []
    rng = random.Random(args.seed)
    with TemporaryDirectory() as temp:
        work = Path(temp)
        checkers = rebuild.masks.compilers(work) if args.certify else None
        for pair in args.pairs:
            for has_extra in args.singletons:
                for colour in ([0,1] if args.minimum%2==0 else [0]):
                    src = (read(HERE/args.from_path)['vertices'] if args.from_path else
                           read(M/'324-maximising-a-returning-arm/two-return-constructions.json')['59-0-89']['vertices'])
                    candidates = sorted({v-256 for v in src if v>=256}-set(ARM+VARIABLE[pair]+COMMON+[42]))
                    pins = sorted(rng.sample(candidates,args.retain))
                    row = search(args,pair,has_extra,colour,work,checkers,pins)
                    rows.append(row)
                    save(ledger,rows)
                    print(pair,has_extra,colour,args.minimum,row['status'],row.get('edges',''),flush=True)
                    if row.get('edges',0)>=192:
                        return

if __name__=='__main__':
    main()
