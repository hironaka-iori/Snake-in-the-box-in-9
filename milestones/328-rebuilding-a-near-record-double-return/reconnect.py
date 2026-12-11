"""Rebuild a snake around independently shortened native runs, in both facets."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, groupby
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE=Path(__file__).resolve().parent
M=HERE.parent
sys.path.insert(0,str(M/'326-rebuilding-two-connectors'))
from decisions import G, interval, read, rebuild, save
from windows import face_constraints

NEXT=M/'327-releasing-a-tip-for-two-returns'
def source(bank, kind):
    r=read(NEXT/'nearby/matches.json')[bank]['maxima'][kind]
    p=r['ordered_vertices']
    parts=[list(g) for _,g in groupby(p,lambda v:v>>8)]
    main=r['marked_run']
    others=sorted(r['other_nonterminal_native_runs'],key=lambda i:(len(parts[i]),i),reverse=True)
    if kind=='two_short':
        others=[i for i in others if len(parts[i])==3]
    return p,parts[main],[parts[i] for i in others[:2]]

def segment(p,a,b):
    return p[a:len(p)-b]

def formula(required,minimum,colour,pins,banned):
    fixed=set(required)
    degree={v:len(set(interval.N[v])&fixed) for v in range(512)}
    saturated={v for v in fixed if degree[v]==2}
    assert all(degree[v]<=2 for v in fixed)
    component={}
    for v in sorted(fixed):
        if v in component:
            continue
        queue=[v]
        component[v]=v
        for u in queue:
            for w in interval.N[u]:
                if w in fixed and w not in component:
                    component[w]=v
                    queue.append(w)
    available=[v for v in range(512) if v not in fixed and v not in banned and
               degree[v]<=2 and not saturated.intersection(interval.N[v]) and
               len({component[w] for w in interval.N[v] if w in fixed})==degree[v]]
    f=G.Formula()
    x={v:f.variable() for v in available}
    tip={v:f.variable() for v in sorted(fixed|x.keys()) if degree[v]<2}
    f.exactly(list(tip.values()),2)
    for v in pins:
        if v not in fixed:
            f.clauses.append([x[v]] if v in x else [])
    for v in sorted((fixed-saturated)|x.keys()):
        near=[x[w] for w in interval.N[v] if w in x]
        must=[] if v in fixed else [-x[v]]
        d=degree[v]
        G.bounds(f,near,1-d,2-d,must)
        if v in tip:
            t=tip[v]
            if v in x:
                f.clauses.append([-t,x[v]])
            G.bounds(f,near,0,1-d,[-t])
            G.bounds(f,near,2-d,len(near),must+[t])
    for q in (0,1):
        target=(minimum+1)//2 + int(minimum%2==0 and q==colour)
        target-=sum(v.bit_count()%2==q for v in fixed)
        side=[z for v,z in x.items() if v.bit_count()%2==q]
        f.at_most([-z for z in side],len(side)-target)
    for face,cap in interval.faces():
        lits=[x[v] for v in face if v in x]
        cap-=sum(v in fixed for v in face)
        if cap<len(lits):
            f.clauses.extend([-y for y in group] for group in combinations(lits,cap+1))
    face_constraints(f,x,fixed)
    return f,x

def decision(required,minimum,colour,pins,banned,seconds,seed,scratch,checkers):
    fixed=set(required)|set(pins)
    cuts=[]
    row=dict(minimum=minimum,colour=colour,pins=sorted(pins),banned=sorted(banned),
             seed=seed,seconds=seconds,cycle_cuts=cuts,required=sorted(required))
    if fixed.intersection(banned) or any(len(set(interval.N[v])&fixed)>2 for v in fixed):
        return dict(row,status='incompatible-pins')
    f,chosen=formula(fixed,minimum,colour,[],banned)
    end=monotonic()+seconds
    while monotonic()<end:
        cnf=scratch/'frontier.cnf'
        trace=scratch/'raw.lrat'
        row['cnf_sha256']=f.save(cnf)
        trace.unlink(missing_ok=True)
        args=[str(G.SOLVER),'-q',f'--seed={seed}']
        args+=['--lrat','--no-binary',str(cnf),str(trace)] if checkers else [str(cnf)]
        try:
            sol=subprocess.run(args,capture_output=True,timeout=max(.02,end-monotonic()))
        except subprocess.TimeoutExpired:
            break
        if sol.returncode==20:
            if not checkers:
                return dict(row,status='unarchived-infeasible')
            archive=rebuild.masks.p.joins.archive
            orig,spool,trim=scratch/'orig.gz',scratch/'hints.bin',scratch/'short.lrat'
            archive(trace,orig)
            subprocess.run([str(checkers[1]),str(len(f.clauses)),str(orig),str(spool),str(trim)],
                           check=True,capture_output=True,timeout=100)
            proof=HERE/'proofs'/(row['cnf_sha256']+'.lrat.gz')
            proof.parent.mkdir(exist_ok=True)
            digest=archive(trim,proof)
            return dict(row,status='excluded',proof=proof.name,raw_sha256=digest,
                        replay=rebuild.masks.p.check_proof(cnf,proof,checkers[0]))
        if sol.returncode!=10:
            raise RuntimeError((sol.returncode,sol.stderr))
        positive={int(z) for line in sol.stdout.splitlines() if line.startswith(b'v ') for z in line.split()[1:]}
        path,rings=interval.walk(fixed|{v for v,z in chosen.items() if z in positive})
        if rings:
            for ring in rings:
                assert all(len(set(interval.N[v])&set(ring))==2 for v in ring)
                f.clauses.append([-chosen[v] for v in ring if v in chosen])
            cuts.extend(rings)
            continue
        assert len(path)-1>=minimum and len(set(path))==len(path)
        assert all(((v^path[j]).bit_count()==1)==(j==i+1)
                   for i,v in enumerate(path) for j in range(i+1,len(path)))
        key=sha256(','.join(map(str,path)).encode()).hexdigest()[:12]
        name=f'witness-{len(path)-1}-{key}.json'
        save(HERE/name,dict(edges=len(path)-1,vertices=path,
                             facet_runs=[len(list(g))-1 for _,g in groupby(path,lambda v:v>>8)]))
        return dict(row,status='witness',edges=len(path)-1,file=name)
    return dict(row,status='open')

def main():
    ap=ArgumentParser()
    ap.add_argument('minimum',type=int)
    ap.add_argument('--bank',default='near190')
    ap.add_argument('--kind',default='any')
    ap.add_argument('--trim',type=int,nargs=4,default=[0,0,0,0])
    ap.add_argument('--keep-ports',action='store_true')
    ap.add_argument('--native-fixed',action='store_true')
    ap.add_argument('--pin',type=int,default=0)
    ap.add_argument('--seconds',type=float,default=6)
    ap.add_argument('--seed',type=int,default=328)
    ap.add_argument('--repeat',type=int,default=1)
    ap.add_argument('--certify',action='store_true')
    args=ap.parse_args()
    p,arm,returned=source(args.bank,args.kind)
    a,b,c,d=args.trim
    runs=[arm,segment(returned[0],a,b),segment(returned[1],c,d)]
    assert all(len(r)>=3 for r in runs) and all(v<256 for r in runs for v in r)
    fixed=set().union(*runs)
    if args.keep_ports:
        fixed.update(v+256 for r in runs[1:] for v in (r[0],r[-1]))
    banned=set(range(256))-set(v for v in p if v<256) if args.native_fixed else set()
    if args.native_fixed:
        fixed.update(v for v in p if v<256)
    rng=random.Random(args.seed)
    dest=HERE/f'decisions-{args.seed}.json'
    out=[]
    with TemporaryDirectory() as tmp:
        scratch=Path(tmp)
        checkers=rebuild.masks.compilers(scratch) if args.certify else None
        for k in range(args.repeat):
            pins=sorted(rng.sample(sorted(set(p)-fixed-banned),args.pin))
            for q in ([0,1] if args.minimum%2==0 else [0]):
                row=decision(fixed,args.minimum,q,pins,banned,args.seconds,rng.randrange(2**30),scratch,checkers)
                row.update(bank=args.bank,kind=args.kind,trim=args.trim,required_return_crossings=args.keep_ports)
                out.append(row)
                save(dest,out)
                print(k,q,row['status'],row.get('edges'),flush=True)
                if row.get('edges',0)>=192:
                    return

if __name__=='__main__':
    main()
