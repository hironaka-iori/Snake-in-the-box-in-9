"""Cover all one-step port relocations from one labelled seed in one decision."""
from argparse import ArgumentParser
from itertools import groupby
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'328-rebuilding-a-near-record-double-return'))
from reconnect import G, formula, interval, read, rebuild, save
from hashlib import sha256

def prepare(row, minimum, colour):
    pieces=row.get('runs')
    if pieces is None:
        pieces=[list(g) for _,g in groupby(row['ordered_vertices'],lambda v:v>>8)]
    options=[]
    for move in row['moves']:
        runs=[move['replacement'] if i==move['run_index'] else p
              for i,p in enumerate(pieces) if p[0]<256]
        options.append((set().union(*runs),set(move['far_ports']),runs))
    always=set.intersection(*(opts[0] for opts in options))
    possible=set.union(*(opts[0] for opts in options))
    # A mirror that is forbidden in every alternative cannot occur.
    dead_far=set.intersection(*({v+256 for p in runs for v in p[1:-1]} for _,_,runs in options))
    f,x=formula(always,minimum,colour,[],(set(range(256))-possible)|dead_far)
    selectors=[f.variable() for _ in options]
    f.clauses.append(selectors)
    for s,(native,ports,runs) in zip(selectors,options):
        for v in sorted(possible-always):
            if v in x:
                f.clauses.append([-s,x[v] if v in native else -x[v]])
            elif v in native:
                f.clauses.append([-s])
        for v in sorted(ports):
            f.clauses.append([-s,x[v]] if v in x else [-s])
        for p in runs:
            ends=sorted({p[0]+256,p[-1]+256})
            f.clauses.append([-s]+[x[v] for v in ends if v in x])
            f.clauses.extend([-s,-x[v+256]] for v in p[1:-1] if v+256 in x)
    return f,x,always,selectors,options

def decide(row,args,colour,work,binaries):
    f,x,always,selectors,options=prepare(row,args.minimum,colour)
    limit=monotonic()+args.seconds
    cycles=[]
    result=dict(minimum=args.minimum,colour=colour,seed=args.seed,seconds=args.seconds,cycles=cycles)
    while monotonic()<limit:
        cnf,trace=work/'group.cnf',work/'trace.lrat'
        trace.unlink(missing_ok=True)
        h=f.save(cnf)
        result['cnf_sha256']=h
        cmd=[str(G.SOLVER),'-q',f'--seed={args.seed}']
        cmd+=['--lrat','--no-binary',str(cnf),str(trace)] if binaries else [str(cnf)]
        try:
            sol=subprocess.run(cmd,capture_output=True,timeout=max(.02,limit-monotonic()))
        except subprocess.TimeoutExpired:
            break
        if sol.returncode==20:
            if not binaries:
                return dict(result,status='unarchived-infeasible')
            orig,hints,trim=work/'orig.gz',work/'hints.bin',work/'short.lrat'
            archive=rebuild.masks.p.joins.archive
            archive(trace,orig)
            subprocess.run([str(binaries[1]),str(len(f.clauses)),str(orig),str(hints),str(trim)],
                           check=True,capture_output=True,timeout=110)
            dest=HERE/'proofs'/(h+'.lrat.gz')
            dest.parent.mkdir(exist_ok=True)
            digest=archive(trim,dest)
            return dict(result,status='excluded',proof=dest.name,raw_sha256=digest,
                        replay=rebuild.masks.p.check_proof(cnf,dest,binaries[0]))
        if sol.returncode!=10:
            raise RuntimeError((sol.returncode,sol.stderr))
        vals={int(z) for line in sol.stdout.splitlines() if line.startswith(b'v ') for z in line.split()[1:]}
        p,rings=interval.walk(always|{v for v,z in x.items() if z in vals})
        if rings:
            for r in rings:
                assert all(len(set(interval.N[v])&set(r))==2 for v in r)
                f.clauses.append([-x[v] for v in r if v in x])
            cycles.extend(rings)
            continue
        ids=[i for i,s in enumerate(selectors) if s in vals]
        assert ids and len(p)>args.minimum and len(set(p))==len(p)
        assert all(((a^p[j]).bit_count()==1)==(j==i+1) for i,a in enumerate(p) for j in range(i+1,len(p)))
        for i in ids:
            assert {v for v in p if v<256}==options[i][0] and options[i][1]<=set(p)
        key=sha256(','.join(map(str,p)).encode()).hexdigest()[:12]
        file=f'witness-{len(p)-1}-{key}.json'
        save(HERE/file,dict(vertices=p,edges=len(p)-1))
        return dict(result,status='witness',file=file,edges=len(p)-1,moves=ids)
    return dict(result,status='open')

if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('minimum',type=int)
    ap.add_argument('--parents',nargs='+',required=True)
    ap.add_argument('--seconds',type=float,default=12)
    ap.add_argument('--seed',type=int,default=32920)
    ap.add_argument('--certify',action='store_true')
    a=ap.parse_args()
    catalogue=read(HERE/'geometry/catalogue.json')
    ledger=[]
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        binaries=rebuild.masks.compilers(work) if a.certify else None
        for label in a.parents:
            for q in ([0,1] if a.minimum%2==0 else [0]):
                row=decide(catalogue[label],a,q,work,binaries)
                row['parent']=label
                ledger.append(row)
                save(HERE/f'one-step-{a.seed}.json',ledger)
                print(label,q,row['status'],row.get('edges'),flush=True)
                if row.get('edges',0)>=192: raise SystemExit
