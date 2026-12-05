"""Decide whether an induced 192-edge path in Q9 can contain a given Q8 interval."""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
sys.path.insert(0,str(M/'282-eight-dimensional-middle-in-the-full-cube'))
from middles import check, middle_runs, read, rebuild, save, shape
import returns
import interval
from local_faces import capacities

DONORS = {r['donor_index']:r['path'] for r in
          read(M/'248-rooted-arm-capacity/parents.json')['rows']
          if r['donor_index'] in (30,49,59,69,73)}
OLD = {k:r['middle'] for k,r in read(M/'282-eight-dimensional-middle-in-the-full-cube/geometry.json').items()}
OLD['central91'] = read(M/'284-unrestricted-93-edge-middle/decisions.json')['central-91']['core']
OLD.update({'whole96-'+str(number):p for number,p in DONORS.items()})
OLD['Carlson98'] = read(M/'321-rejoining-a-severed-arm/carlson-192.json')['donor']


@lru_cache(maxsize=1)
def fours():
    result = []
    for axes in combinations(range(9),4):
        offsets = [0]
        for a in axes:
            offsets += [v | (1<<a) for v in offsets]
        for start in range(512):
            if start & offsets[-1] == 0:
                result.append([start | v for v in offsets])
    return result


def face_constraints(cnf, chosen, frozen):
    table=capacities()
    for sites in fours():
        mask=0
        fixed=0
        lits=[]
        for i,v in enumerate(sites):
            if v in chosen:
                mask |= 1<<i
                lits.append(chosen[v])
            elif v in frozen:
                mask |= 1<<i
                fixed += 1
        limit=table[mask]-fixed
        if limit>=len(lits):
            continue
        assert limit>=0
        if comb(len(lits),limit+1)<=64:
            cnf.clauses.extend([-x for x in group] for group in combinations(lits,limit+1))
        else:
            cnf.at_most(lits,limit)


def patterns(old):
    out={}
    for ident,p in old.items():
        out.setdefault(len(p),{})[shape(p)]=ident
    return out


def match(p, catalogue):
    for n,words in catalogue.items():
        for i in range(len(p)-n+1):
            ident=words.get(shape(p[i:i+n]))
            if ident is not None:
                return dict(known=ident,start=i,vertices=n)
    return None


def forbidden_completions(core, catalogue):
    # A longer known forbidden interval cannot all be occupied in an induced
    # path. Its edges would force it to occur consecutively, up to reversal.
    answer={}
    fixed=set(core)
    for p in middle_runs(core):
        hit=match(p,catalogue)
        if hit:
            i=hit['start']
            section=p[i:i+hit['vertices']]
            extra=tuple(sorted(set(section)-fixed))
            if extra:
                answer.setdefault(extra,dict(known=hit['known'],path=section,extra=extra))
    minimal=[]
    for xs in sorted(answer,key=lambda t:(len(t),t)):
        if not any(set(r['extra'])<=set(xs) for r in minimal):
            minimal.append(answer[xs])
    return minimal


def formula(core, parity, cuts, bans, pin=None):
    f,chosen=interval.encode(core,192,parity,cuts)
    frozen=set(core[1:-1])
    face_constraints(f,chosen,frozen)
    for ban in bans:
        if all(v in chosen for v in ban['extra']):
            f.clauses.append([-chosen[v] for v in ban['extra']])
    if pin is not None:
        for x,value in pin:
            if x in chosen:
                f.clauses.append([chosen[x] if value else -chosen[x]])
            elif (x in frozen)!=value:
                f.clauses.append([])
    return f,chosen


def solve(core,parity,bans,scratch,native,seconds,pin=None):
    deadline=monotonic()+seconds
    cuts=[]
    while True:
        f,chosen=formula(core,parity,cuts,bans,pin)
        cnf,trace=scratch/'window.cnf',scratch/'case.lrat'
        trace.unlink(missing_ok=True)
        h=f.save(cnf)
        case=dict(parity=parity,cnf_sha256=h,clauses=len(f.clauses),cycles=cuts,seconds=seconds)
        if pin is not None:
            case['pin']=pin
        try:
            sol=subprocess.run([str(interval.G.SOLVER),'-q','--seed=1','--lrat','--no-binary',
                                str(cnf),str(trace)],capture_output=True,timeout=max(.02,deadline-monotonic()))
        except subprocess.TimeoutExpired:
            return dict(**case,status='open')
        if sol.returncode==20:
            assert b's UNSATISFIABLE' in sol.stdout
            dest=HERE/'proofs'/(h+'.lrat.gz')
            dest.parent.mkdir(exist_ok=True)
            raw,orig,spool=scratch/'short.lrat',scratch/'orig.lrat.gz',scratch/'hints.bin'
            rebuild.masks.p.joins.archive(trace,orig)
            subprocess.run([str(native[1]),str(len(f.clauses)),str(orig),str(spool),str(raw)],
                           check=True,capture_output=True,timeout=110)
            spool.unlink()
            digest=rebuild.masks.p.joins.archive(raw,dest)
            replay=rebuild.masks.p.check_proof(cnf,dest,native[0])
            return dict(**case,status='excluded',proof=dest.name,raw_sha256=digest,replay=replay)
        if sol.returncode!=10 or b's SATISFIABLE' not in sol.stdout:
            raise RuntimeError((sol.returncode,sol.stderr))
        pos={int(t) for line in sol.stdout.splitlines() if line.startswith(b'v ') for t in line.split()[1:]}
        sites=set(core[1:-1])|{v for v,x in chosen.items() if x in pos}
        assert len(sites)==193
        path,extra=interval.walk(sites)
        if extra:
            cuts.extend(extra)
            continue
        check(path)
        assert any(path[i:i+len(core)] in (core,core[::-1]) for i in range(len(path)-len(core)+1))
        save(HERE.parent/'longer-snake.json', dict(edges=192,vertices=path))
        return dict(**case,status='witness',path=path)


def complete(row):
    return row.get('transfer') or all(row.get('cases',{}).get(str(q),{}).get('status')=='excluded' for q in (0,1))


def main():
    ap=ArgumentParser()
    ap.add_argument('lengths',type=int,nargs='+')
    ap.add_argument('--seconds',type=int,default=5)
    ap.add_argument('--central',action='store_true')
    ap.add_argument('--donors',nargs='+',type=int,default=sorted(DONORS))
    ap.add_argument('--limit',type=int,default=99999)
    args=ap.parse_args()
    dest=HERE/'decisions.json'
    ledger=read(dest) if dest.exists() else {}
    settled=dict(OLD)
    for name,row in ledger.items():
        if complete(row):
            settled[name]=row['core']
    started=0
    with TemporaryDirectory() as tmp:
        scratch=Path(tmp)
        native=rebuild.masks.compilers(scratch)
        for length in args.lengths:
            for donor in args.donors:
                p=DONORS[donor]
                offsets=list(range(len(p)-length))
                if args.central:
                    offsets=[offsets[len(offsets)//2]]
                for k in offsets:
                    core=p[k:k+length+1]
                    name=f'{donor}-{k}-{length}'
                    row=ledger.setdefault(name,dict(donor=donor,start=k,edges=length,core=core,cases={}))
                    if complete(row):
                        continue
                    catalogue=patterns(settled)
                    hit=match(core,catalogue)
                    if hit:
                        row['transfer']=hit
                        settled[name]=core
                        save(dest,ledger)
                        continue
                    if 'bans' not in row:
                        row['bans']=forbidden_completions(core,catalogue)
                    for parity in (0,1):
                        prior=row['cases'].get(str(parity),{})
                        if prior.get('status') in ('excluded','witness'):
                            continue
                        if prior.get('status')=='open' and prior['seconds']>=args.seconds:
                            continue
                        if started>=args.limit:
                            return
                        r=solve(core,parity,row['bans'],scratch,native,args.seconds)
                        started+=1
                        row['cases'][str(parity)]=r
                        print(name,parity,r['status'],len(row['bans']),flush=True)
                        save(dest,ledger)
                        if r['status']=='witness':
                            return
                    if complete(row):
                        settled[name]=core
                    save(dest,ledger)

if __name__=='__main__':
    main()
