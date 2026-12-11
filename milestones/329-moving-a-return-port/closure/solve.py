"""Choose a reachable native occupation and optimise an unrestricted opposite facet."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from membership import HERE, ITERATIONS, constrain, diagram, family
from replay import path_order

M = HERE.parents[1]
sys.path.insert(0,str(M/'328-rebuilding-a-near-record-double-return'))
from reconnect import G, formula, interval, read, rebuild, save
from return_search import short_cycles


def add_ring(f,x,fixed,ring):
    sites=set(ring)
    assert sites and len(sites)==len(ring) and sites <= fixed | x.keys()
    assert all(len(sites.intersection(interval.N[v]))==2 for v in sites)
    f.clauses.append([-x[v] for v in sorted(sites) if v in x])


def encode(rows, label, minimum, colour, component_cuts=False):
    graph=diagram(rows)
    natives=[r['native'] for r in rows]
    common=frozenset.intersection(*natives)
    allowed=frozenset.union(*natives)
    compulsory=frozenset.intersection(*(r['ports'] for r in rows))
    fixed=set(common)|{256+v for v in compulsory}
    saturated=frozenset.intersection(*(frozenset(v for v in native
        if sum((v^1<<b) in native for b in range(8))==2) for native in natives))
    banned=(set(range(256))-allowed)|{v+256 for v in saturated}
    # With either majority, the odd threshold supplies the common parity lower bounds.
    need=minimum-int(minimum%2==0 and colour is None)
    f,x=formula(fixed,need,colour or 0,[],banned)
    constrain(f,x,fixed,graph)
    moving=frozenset.union(*(r['moving'] for r in rows))
    for v in sorted(moving & (fixed|x.keys())):
        d=len(fixed.intersection(interval.N[v]))
        neighbours=[x[w] for w in interval.N[v] if w in x]
        G.bounds(f,neighbours,2-d,len(neighbours),[] if v in fixed else [-x[v]])
    # Every native state retains the same number of vertices.
    sizes={len(n) for n in natives}
    assert len(sizes)==1
    native_size,=sizes
    far={v:y for v,y in x.items() if v>=256}
    fixed_far={v for v in fixed if v>=256}
    required=minimum+1-native_size-len(fixed_far)
    f.at_most([-z for z in far.values()],len(far)-required)
    native_parities=sorted({tuple(sum(v.bit_count()%2==q for v in n) for q in (0,1)) for n in natives})
    for q in (0,1):
        target=(need+1)//2 + int(need%2==0 and colour==q)
        target-=max(p[q] for p in native_parities)+sum(v.bit_count()%2==q for v in fixed_far)
        side=[z for v,z in far.items() if v.bit_count()%2==q]
        f.at_most([-z for z in side],len(side)-target)
    seed=read(HERE.parent/'geometry'/'catalogue.json')[label]
    parts=[list(g) for _,g in groupby(seed['ordered_vertices'],lambda v:v>>8)]
    main=parts[seed['marked_run']]
    if component_cuts:
        unchanged=[parts[i] for i in seed['native_run_indices']
                   if i==seed['marked_run'] or i in (0,len(parts)-1)]
        for p in unchanged:
            ends={v+256 for v in (p[0],p[-1])}
            if not ends & fixed:
                f.clauses.append([x[v] for v in sorted(ends) if v in x])
    short_options={tuple(path_order(r['short'])) for r in rows}
    if component_cuts and len(rows)<=8:
        short_options.update(tuple(path_order(r['moving']-r['short'])) for r in rows)
    initial=sorted({tuple(ring) for p in sorted(short_options) for ring in short_cycles(main,list(p))
                    if set(ring)<=fixed|x.keys()})
    for ring in initial:
        add_ring(f,x,fixed,ring)
    return f,x,fixed,dict(variable_native_sites=list(graph['order']),bdd_nodes=len(graph['nodes'])-2,
                          accepted_native_states=graph['accepted'],native_parities=native_parities,
                          initial_cycle_count=len(initial))


def decision(args,q,scratch,tools):
    rows=family(args.family,args.short,args.ids)
    f,x,fixed,stats=encode(rows,args.family,args.minimum,q,args.component_cuts)
    catalogue=ITERATIONS/(args.family+'.json.gz')
    row=dict(family=args.family,short=args.short,ids=args.ids,minimum=args.minimum,colour=q,
             seconds=args.seconds,seed=args.seed,component_cuts=args.component_cuts,
             catalogue_sha256=sha256(catalogue.read_bytes()).hexdigest(),
             cycle_cuts=[],**stats)
    selected={r['native']:r for r in rows}
    cnf,trace=scratch/'closure.cnf',scratch/'raw.lrat'
    end=monotonic()+args.seconds
    while monotonic()<end:
        row['cnf_sha256']=f.save(cnf)
        row['variables'],row['clauses']=f.count,len(f.clauses)
        trace.unlink(missing_ok=True)
        cmd=[str(G.SOLVER),'-q',f'--seed={args.seed}']
        cmd+=(['--lrat','--no-binary',str(cnf),str(trace)] if tools else [str(cnf)])
        try:
            res=subprocess.run(cmd,capture_output=True,timeout=max(.05,end-monotonic()))
        except subprocess.TimeoutExpired:
            break
        if res.returncode==20:
            assert b's UNSATISFIABLE' in res.stdout
            if not tools:
                return dict(row,status='unarchived-infeasible')
            archive=rebuild.masks.p.joins.archive
            orig,hints,trim=scratch/'original.gz',scratch/'hints.bin',scratch/'trim.lrat'
            archive(trace,orig)
            subprocess.run([str(tools[1]),str(len(f.clauses)),str(orig),str(hints),str(trim)],
                           check=True,capture_output=True,timeout=90)
            proofs=HERE/'proofs'
            proofs.mkdir(exist_ok=True)
            dest=proofs/(row['cnf_sha256']+'.lrat.gz')
            raw=archive(trim,dest)
            receipt=rebuild.masks.p.check_proof(cnf,dest,tools[0])
            return dict(row,status='excluded',proof=dest.name,raw_sha256=raw,replay=receipt)
        if res.returncode!=10:
            raise RuntimeError((res.returncode,res.stderr))
        truth={int(z) for line in res.stdout.splitlines() if line.startswith(b'v ') for z in line.split()[1:]}
        sites=fixed|{v for v,z in x.items() if z in truth}
        native=frozenset(v for v in sites if v<256)
        state=selected[native]
        assert all(256+v in sites for v in state['ports'])
        path,rings=interval.walk(sites)
        if rings:
            for ring in rings:
                add_ring(f,x,fixed,ring)
            row['cycle_cuts'].extend(rings)
            continue
        assert len(path)==len(sites)==len(set(path)) and len(path)-1>=args.minimum
        assert all(((v^path[j]).bit_count()==1)==(j==i+1)
                   for i,v in enumerate(path) for j in range(i+1,len(path)))
        key=sha256(','.join(map(str,path)).encode('ascii')).hexdigest()[:12]
        name=f'witness-{len(path)-1}-{key}.json'
        save(HERE/name,dict(edges=len(path)-1,vertices=path,family=args.family,native_state=state['id']))
        return dict(row,status='witness',edges=len(path)-1,native_state=state['id'],file=name)
    return dict(row,status='open')


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('minimum',type=int)
    ap.add_argument('--family',choices=['near190-any','records-any'],required=True)
    ap.add_argument('--short',choices=['all','changed','0','1','2'],default='all')
    ap.add_argument('--ids',nargs='+',type=int)
    ap.add_argument('--colour',choices=['either','both','0','1'],default='either')
    ap.add_argument('--seconds',type=float,default=20)
    ap.add_argument('--seed',type=int,default=329)
    ap.add_argument('--certify',action='store_true')
    ap.add_argument('--component-cuts',action='store_true')
    args=ap.parse_args()
    ledger=HERE/'results.json'
    results=read(ledger) if ledger.exists() else []
    cases=([None] if args.minimum%2 or args.colour=='either' else
           [0,1] if args.colour=='both' else [int(args.colour)])
    with TemporaryDirectory() as folder:
        work=Path(folder)
        checkers=rebuild.masks.compilers(work) if args.certify else None
        for q in cases:
            row=decision(args,q,work,checkers)
            results.append(row)
            save(ledger,results)
            print(args.family,args.short,row['accepted_native_states'],args.minimum,q,
                  row['status'],row.get('edges',''),flush=True)
            if row.get('edges',0)>=192:
                break
