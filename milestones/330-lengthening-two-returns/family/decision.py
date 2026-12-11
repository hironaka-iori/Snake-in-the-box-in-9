"""Free opposite-facet decisions for the lengthened short return."""
from hashlib import sha256
from pathlib import Path
from time import monotonic
import subprocess
import sys

HERE=Path(__file__).resolve().parent
BEFORE=HERE.parents[1]/'329-moving-a-return-port'
sys.path.insert(0,str(BEFORE/'closure'))
from solve import G, ITERATIONS, add_ring, encode, interval, rebuild, save

def decision(rows,args,q,scratch,tools):
    if args.compartment:
        from compartment import prepare
        f,x,fixed,stats=prepare(rows,args.minimum)
    else:
        f,x,fixed,stats=encode(rows,args.family,args.minimum,q,args.component_cuts)
    catalogue=ITERATIONS/(args.family+'.json.gz')
    row=dict(family='unique-13',ids=[r['id'] for r in rows],minimum=args.minimum,colour=q,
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
        state=selected.get(native,{'id':None})
        if not args.compartment:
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
        description='long-compartment' if args.compartment else 'unique-13'
        save(HERE/name,dict(edges=len(path)-1,vertices=path,family=description,native_state=state['id']))
        return dict(row,status='witness',edges=len(path)-1,native_state=state['id'],file=name)
    return dict(row,status='open')


