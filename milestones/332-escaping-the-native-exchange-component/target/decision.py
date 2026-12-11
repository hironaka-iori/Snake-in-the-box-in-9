"""Solve a free-opposite-facet case, retaining independently replayed LRAT exclusions."""
from hashlib import sha256
from time import monotonic
import subprocess
from model import G,HERE,N,catalogue,dynamic_cut,encode,interval,rebuild,save

def verify_path(path,rows,minimum):
    assert len(path)-1>=minimum and len(path)==len(set(path))
    assert all(0<=v<512 for v in path)
    assert all(((v^path[j]).bit_count()==1)==(j==i+1)
               for i,v in enumerate(path) for j in range(i+1,len(path)))
    native={v for v in path if v<256}
    state,=[r for r in rows if native==r['native']]
    assert {256+v for pair in state['pairs'][2:] for v in pair}<=set(path)
    return state['id']

def solve(ids,extra,minimum,seconds,seed,work,binaries,repair=None,square=False):
    rows=catalogue(ids,extra)
    f,x,selectors,stats=encode(rows,minimum)
    if repair is not None:
        add_archive_bound(f,x,repair)
    if square:
        assert extra==[193] and repair is None
        add_square_residual(f,x,rows)
    record=dict(ids=ids,extensions=extra,minimum=minimum,seconds=seconds,seed=seed,
        maximum_archive_far_omissions=repair,square_residual=square,cycle_cuts=[],**stats)
    cnf,trace=work/'decision.cnf',work/'decision.lrat'
    deadline=monotonic()+seconds
    while monotonic()<deadline:
        digest=f.save(cnf)
        record.update(cnf_sha256=digest,variables=f.count,clauses=len(f.clauses))
        trace.unlink(missing_ok=True)
        args=[str(G.SOLVER),'-q','--seed='+str(seed)]
        args+=['--lrat','--no-binary',str(cnf),str(trace)] if binaries else [str(cnf)]
        try:
            out=subprocess.run(args,capture_output=True,timeout=max(.05,deadline-monotonic()))
        except subprocess.TimeoutExpired:
            break
        if out.returncode==20:
            assert b's UNSATISFIABLE' in out.stdout
            if not binaries:
                return dict(record,status='unarchived-infeasible')
            archive=rebuild.masks.p.joins.archive
            packed,hints,trim=work/'original.gz',work/'hints.bin',work/'trim.lrat'
            archive(trace,packed)
            subprocess.run([str(binaries[1]),str(len(f.clauses)),str(packed),str(hints),str(trim)],
                           check=True,capture_output=True,timeout=80)
            proof=HERE/'proofs'/(digest+'.lrat.gz')
            proof.parent.mkdir(exist_ok=True)
            pending=work/'verified.lrat.gz'
            raw_digest=archive(trim,pending)
            receipt=rebuild.masks.p.check_proof(cnf,pending,binaries[0])
            proof.write_bytes(pending.read_bytes())
            return dict(record,status='excluded',proof=proof.name,raw_sha256=raw_digest,
                        compressed_bytes=proof.stat().st_size,replay=receipt)
        if out.returncode!=10:
            raise RuntimeError((out.returncode,out.stderr))
        truth={int(z) for line in out.stdout.splitlines() if line.startswith(b'v ') for z in line.split()[1:]}
        state=next(r for r,sel in zip(rows,selectors) if sel in truth)
        occupied=state['native']|{256+v for v,z in x.items() if z in truth}
        path,rings=interval.walk(occupied)
        if rings:
            for ring in rings:
                dynamic_cut(f,x,rows,selectors,ring)
            record['cycle_cuts'].extend(rings)
            continue
        assert len(path)==len(occupied)
        i=verify_path(path,rows,minimum)
        key=sha256(','.join(map(str,path)).encode('ascii')).hexdigest()[:12]
        name=f'witness-{len(path)-1}-{key}.json'
        save(HERE/name,dict(edges=len(path)-1,vertices=path,long_index=i,extensions=extra))
        return dict(record,status='witness',edges=len(path)-1,file=name,long_index=i,
                    distinct_vertices=len(path),verified_pairs=len(path)*(len(path)-1)//2)
    return dict(record,status='open')

def add_archive_bound(f,x,limit):
    from model import M,read
    source=read(M/'330-lengthening-two-returns/sources/return-witness-191-18.json')
    old={v-256 for v in source['vertices'] if v>=256}
    f.at_most([-x[v] for v in sorted(old) if v in x],limit-len(old-x.keys()))

def add_square_residual(f,x,rows):
    # In all other patterns the 34--42 square gives an equally long or longer
    # snake on the already excluded native support extended by vertex 42.
    for row in rows:
        assert row['native'].intersection(N[42])=={34} and 42 not in row['native']
        assert not set(row['pairs'][2]+row['pairs'][3]).intersection(N[42])
    f.clauses.append([x[34]] if 34 in x else [])
    if 42 in x:
        f.clauses.append([-x[42]])
    f.clauses.append([x[w] for w in N[34] if w in x])
