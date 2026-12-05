"""Seek a 192-edge construction at the first possible nonterminal return."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from windows import HERE,M,DONORS,check,interval,middle_runs,read,rebuild,returns,save,shape
from middles import uncontacted

G=interval.G


def geometry():
    core=DONORS[30][:93]
    triple=[48,52,53]
    assert uncontacted(core)==triple and (48^52).bit_count()==(52^53).bit_count()==1
    possible=[p for p in middle_runs(core) if set(triple)<=set(uncontacted(p))]
    assert possible
    return core,triple,possible


def encode(run,triple,target,majority,cycles,bridges=()):
    fixed=set(run+triple)
    native_ends={run[0],run[-1]}
    return_ends={triple[0],triple[-1]}
    contact=native_ends|return_ends
    f=G.Formula()
    far={v:f.variable() for v in range(256) if v not in fixed-contact}
    for v in sorted(return_ends):
        f.clauses.append([far[v]])
    f.clauses.append([far[v] for v in sorted(native_ends)])
    flag={v:f.variable() for v in far if target%2==1 or (v.bit_count()+1)%2==majority}
    for q in (0,1):
        desired=(target+1)//2+int(target%2==0 and majority==q)
        f.exactly([x for v,x in far.items() if (v.bit_count()+1)%2==q],
                  desired-sum(v.bit_count()%2==q for v in fixed))
        native=[v for v in sorted(native_ends) if v.bit_count()%2==q]
        if target%2==0 and q!=majority:
            for v in native:
                f.clauses.append([far[v]])
        else:
            available=[z for v,z in flag.items() if (v.bit_count()+1)%2==q]
            f.exactly(available+[-far[v] for v in native],1 if target%2 else 2)
    for v,x in far.items():
        near=[far[v^(1<<b)] for b in range(8) if v^(1<<b) in far]
        prev=int(v in contact)
        if v in flag:
            t=flag[v]
            f.clauses.append([-t,x])
            G.bounds(f,near,1-prev,2-prev,[-x])
            G.bounds(f,near,0,1-prev,[-t])
            G.bounds(f,near,2-prev,len(near),[-x,t])
        else:
            G.bounds(f,near,2-prev,2-prev,[-x])
    G.face_bounds(f,far)
    returns.face_four(f,far,fixed)
    for cycle in list(bridges)+cycles:
        ring=set(cycle)
        assert len(ring)==len(cycle) and all(len(set(interval.N[v])&ring)==2 for v in ring)
        f.clauses.append([-far[v-256] for v in sorted(ring) if v>=256])
    return f,far


def short_cycles(run,triple):
    # A second route between the ends of any fixed native component would
    # close a cycle. Enumerate short opposite-facet routes before solving.
    fixed=set(run+triple)
    sites=set(range(256))-(fixed-{run[0],run[-1],triple[0],triple[-1]})
    cycles=[]
    for comp in (triple,run):
        a,z=comp[0],comp[-1]
        frontier=[[a]]
        distance={z:0}
        queue=[z]
        for v in queue:
            for w in interval.N[v][:8]:
                if w in sites and w not in distance:
                    distance[w]=distance[v]+1
                    queue.append(w)
        if a not in distance:
            continue
        limit=min(distance[a]+2,9)
        for k in range(limit):
            more=[]
            for path in frontier:
                stop=False
                for w in interval.N[path[-1]][:8]:
                    if w in path or w not in sites or k+1+distance.get(w,99)>limit:
                        continue
                    if any((w^v).bit_count()==1 for v in path[:-1]):
                        continue
                    if w==z:
                        cycles.append(sorted(comp+[v+256 for v in path+[w]]))
                        if len(cycles)>=48:
                            stop=True
                            break
                    else:
                        more.append(path+[w])
                if stop:
                    return cycles
            frontier=more
    return cycles


def decide(run,triple,target,parity,folder,native,seconds,seed,bridges,minimal=False):
    start=monotonic()
    cycles=[]
    while True:
        f,far=encode(run,triple,target,parity,cycles,bridges)
        if minimal:
            # A minimal span starts at a main-run tip and ends immediately
            # after the last crossing, above a tip of the returned path.
            f.clauses.append([-far[run[0]],-far[run[-1]]])
            end_choice=f.variable()
            for tip,switch in [(triple[0],end_choice),(triple[-1],-end_choice)]:
                for bit in range(8):
                    neighbour=tip^(1<<bit)
                    if neighbour in far:
                        f.clauses.append([switch,-far[neighbour]])
        cnf,trace=folder/'return.cnf',folder/'trace.lrat'
        trace.unlink(missing_ok=True)
        h=f.save(cnf)
        out=dict(target=target,majority=parity,cnf_sha256=h,clauses=len(f.clauses),
                 seed=seed,seconds=seconds,cycles=cycles,initial_cycles=len(bridges))
        if minimal:
            out['minimal_span']=True
        try:
            result=subprocess.run([str(G.SOLVER),'-q',f'--seed={seed}','--lrat','--no-binary',
                                   str(cnf),str(trace)],capture_output=True,
                                  timeout=max(.02,seconds-(monotonic()-start)))
        except subprocess.TimeoutExpired:
            return dict(**out,status='open')
        if result.returncode==20:
            assert b's UNSATISFIABLE' in result.stdout
            dest=HERE/'proofs'/(h+'.lrat.gz')
            short,orig,spool=folder/'short.lrat',folder/'orig.lrat.gz',folder/'hints.bin'
            rebuild.masks.p.joins.archive(trace,orig)
            subprocess.run([str(native[1]),str(len(f.clauses)),str(orig),str(spool),str(short)],
                           check=True,capture_output=True,timeout=110)
            spool.unlink()
            digest=rebuild.masks.p.joins.archive(short,dest)
            replay=rebuild.masks.p.check_proof(cnf,dest,native[0])
            return dict(**out,status='excluded',proof=dest.name,raw_sha256=digest,replay=replay)
        assert result.returncode==10 and b's SATISFIABLE' in result.stdout
        values={int(v) for line in result.stdout.splitlines() if line.startswith(b'v ') for v in line.split()[1:]}
        sites=set(run+triple)|{v+256 for v,k in far.items() if k in values}
        assert len(sites)==target+1
        p,extra=interval.walk(sites)
        if extra:
            cycles.extend(extra)
            continue
        check(p)
        assert any(p[i:i+len(run)] in (run,run[::-1]) for i in range(len(p)-len(run)+1))
        snippet=[256+triple[0]]+triple+[256+triple[-1]]
        assert any(p[i:i+len(snippet)] in (snippet,snippet[::-1]) for i in range(len(p)-len(snippet)+1))
        if target>=192:
            save(HERE.parent/'longer-snake.json',dict(edges=target,vertices=p))
        return dict(**out,status='witness',path=p)


def main():
    ap=ArgumentParser()
    ap.add_argument('targets',type=int,nargs='+')
    ap.add_argument('--seconds',type=int,default=8)
    ap.add_argument('--seed',type=int,default=1)
    ap.add_argument('--bridges',action='store_true')
    ap.add_argument('--limit',type=int,default=100)
    args=ap.parse_args()
    core,triple,runs=geometry()
    dest=HERE/'genuine-return.json'
    report=read(dest) if dest.exists() else dict(core=core,returned_run=triple,runs=runs,cases={})
    assert report['runs']==runs
    cases=report['cases']
    n=0
    with TemporaryDirectory() as tmp:
        folder=Path(tmp)
        native=rebuild.masks.compilers(folder)
        for target in args.targets:
            for i,run in enumerate(runs):
                bridges=short_cycles(run,triple) if args.bridges else []
                if bridges:
                    recorded=report.setdefault('initial_bridge_cycles',{}).setdefault(str(i),bridges)
                    assert recorded==bridges
                for q in ([0] if target%2 else [0,1]):
                    k=f'{target}-{i}-{q}'
                    old=cases.get(k,{})
                    if old.get('status') in ('witness','excluded'):
                        continue
                    if old.get('status')=='open' and old['seconds']>=args.seconds and (
                        old['seed']==args.seed and bool(old['initial_cycles'])==bool(bridges)):
                        continue
                    if n>=args.limit:
                        return
                    n+=1
                    row=decide(run,triple,target,q,folder,native,args.seconds,args.seed,bridges)
                    cases[k]=row
                    print(k,row['status'],row['initial_cycles'],flush=True)
                    save(dest,report)
                    if row['status']=='witness' and target>=191:
                        return
    print('Native runs',len(runs),'cases',len(cases),flush=True)


if __name__=='__main__':
    main()
