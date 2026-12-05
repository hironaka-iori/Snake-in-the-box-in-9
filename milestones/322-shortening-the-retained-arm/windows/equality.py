"""Search for 191 edges through an eight-dimensional interval outside the archive."""
from argparse import ArgumentParser
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from windows import HERE,M,DONORS,check,face_constraints,interval,read,rebuild,save,shape
from facets import G,returns


@cache
def bank():
    return [row['vertex_sequence'] for row in read(M.parent/'work/bank9.json')]


def placements(core):
    """Any ordered eight-axis interval determines the entire ambient isometry."""
    all_bits={1<<b for b in range(9)}
    target=[u^v for u,v in zip(core,core[1:])]
    assert len(set(target))==8
    placed={}
    for index,path in enumerate(bank()):
        for orientation,line in enumerate((path,path[::-1])):
            word=[u^v for u,v in zip(line,line[1:])]
            for i in range(len(line)-len(core)+1):
                axes={}
                used=set()
                for a,b in zip(word[i:],target):
                    if a in axes:
                        if axes[a]!=b:
                            break
                    else:
                        if b in used:
                            break
                        axes[a]=b
                        used.add(b)
                else:
                    missing,=all_bits-axes.keys()
                    image,=all_bits-used
                    axes[missing]=image
                    def site(x):
                        diff=x^line[i]
                        return core[0]^sum(b for a,b in axes.items() if diff&a)
                    seq=list(map(site,line))
                    assert seq[i:i+len(core)]==core
                    key=tuple(sorted(seq))
                    placed.setdefault(key,dict(index=index,orientation=orientation,start=i))
    return placed


def internal(core,cycles,both):
    # Every original-facet site outside this full donor is forbidden. Both
    # joining sites in the other facet must be present for an interior copy.
    fixed=set(core)
    tips={core[0],core[-1]}
    f=G.Formula()
    far={v:f.variable() for v in range(256) if v not in fixed-tips}
    if both:
        for end in sorted(tips):
            f.clauses.append([far[end]])
    else:
        f.clauses.append([far[end] for end in sorted(tips)])
    flag={v:f.variable() for v in far}
    for q in (0,1):
        f.exactly([z for v,z in far.items() if (v.bit_count()+1)%2==q],
                  96-sum(v.bit_count()%2==q for v in core))
        endpoints=[z for v,z in flag.items() if (v.bit_count()+1)%2==q]
        if not both:
            endpoints.extend(-far[v] for v in sorted(tips) if v.bit_count()%2==q)
        f.exactly(endpoints,1)
    for v,x in far.items():
        neighbours=[far[v^(1<<b)] for b in range(8) if v^(1<<b) in far]
        prev=int(v in tips)
        t=flag[v]
        f.clauses.append([-t,x])
        G.bounds(f,neighbours,1-prev,2-prev,[-x])
        G.bounds(f,neighbours,0,1-prev,[-t])
        G.bounds(f,neighbours,2-prev,len(neighbours),[-x,t])
    G.face_bounds(f,far)
    returns.face_four(f,far,fixed)
    x={v+256:k for v,k in far.items()}
    for cycle in cycles:
        ring=set(cycle)
        assert all(len(set(interval.N[v])&ring)==2 for v in ring)
        f.clauses.append([-x[v] for v in sorted(ring) if v in x])
    return f,x,fixed


def encode(core,mapped,cycles,near,internal_full=False,native_core=False):
    if internal_full or native_core:
        f,x,fixed=internal(core,cycles,internal_full)
    else:
        f,x=interval.encode(core,191,0,cycles)
        fixed=set(core[1:-1])
        face_constraints(f,x,fixed)
    allowed=fixed|x.keys()
    groups=set()
    for sites in sorted(mapped):
        if set(sites)<=allowed:
            f.clauses.append([-x[v] for v in sites if v in x])
        if near:
            for q in (0,1):
                cohort=tuple(v for v in sites if v.bit_count()%2==q)
                assert len(cohort)==96
                groups.add(cohort)
    for cohort in sorted(groups):
        # Round 311: 94 occupied sites of this parity imply archive membership.
        available=[x[v] for v in cohort if v in x]
        f.at_most(available,93-sum(v in fixed for v in cohort))
    return f,x


def search(core,folder,tools,seconds,near,internal_full=False,native_core=False):
    check(core)
    mapped=placements(core)
    assert mapped
    if internal_full:
        assert len(core)==97
        occupied=set(core)
        assert all(not any(w not in occupied and set(interval.N[w])&occupied=={v}
                           for w in interval.N[v][:8]) for v in (core[0],core[-1]))
        assert all(v in occupied or set(interval.N[v])&occupied for v in range(256))
    stop=monotonic()+seconds
    cycles=[]
    while True:
        f,x=encode(core,mapped,cycles,near,internal_full,native_core)
        cnf,trace=folder/'equality.cnf',folder/'equality.lrat'
        trace.unlink(missing_ok=True)
        digest=f.save(cnf)
        result=dict(cnf_sha256=digest,clauses=len(f.clauses),cycles=cycles,seconds=seconds,
                    archive_placements=list(mapped.values()),near=near,require_both_crossings=internal_full)
        if native_core:
            result['exact_original_facet']=True
        try:
            run=subprocess.run([str(interval.G.SOLVER),'-q','--seed=1','--lrat','--no-binary',
                                str(cnf),str(trace)],capture_output=True,timeout=max(.02,stop-monotonic()))
        except subprocess.TimeoutExpired:
            return dict(**result,status='open')
        if run.returncode==20:
            assert b's UNSATISFIABLE' in run.stdout
            dest=HERE/'proofs'/(digest+'.lrat.gz')
            short,orig,spool=folder/'short.lrat',folder/'orig.lrat.gz',folder/'hints.bin'
            rebuild.masks.p.joins.archive(trace,orig)
            subprocess.run([str(tools[1]),str(len(f.clauses)),str(orig),str(spool),str(short)],
                           check=True,capture_output=True,timeout=110)
            spool.unlink()
            h=rebuild.masks.p.joins.archive(short,dest)
            replay=rebuild.masks.p.check_proof(cnf,dest,tools[0])
            return dict(**result,status='catalogue_complete',proof=dest.name,raw_sha256=h,replay=replay)
        assert run.returncode==10 and b's SATISFIABLE' in run.stdout
        values={int(t) for line in run.stdout.splitlines() if line.startswith(b'v ') for t in line.split()[1:]}
        sites=set(core if internal_full or native_core else core[1:-1])|{v for v,k in x.items() if k in values}
        path,extra=interval.walk(sites)
        if extra:
            cycles.extend(extra)
            continue
        assert len(path)==192 and shape(path) not in {shape(q) for q in bank()}
        assert any(path[i:i+len(core)] in (core,core[::-1]) for i in range(len(path)-len(core)+1))
        check(path)
        for line in (path,path[::-1]):
            for v in interval.N[line[-1]]:
                if v not in sites and not(set(interval.N[v])&set(line[:-1])):
                    candidate=line+[v]
                    check(candidate)
                    save(HERE.parent/'longer-snake.json',dict(edges=192,vertices=candidate))
        return dict(**result,status='new_witness',path=path)


def main():
    ap=ArgumentParser()
    ap.add_argument('length',type=int)
    ap.add_argument('--donors',type=int,nargs='+',default=sorted(DONORS))
    ap.add_argument('--seconds',type=int,default=9)
    ap.add_argument('--near',action='store_true')
    ap.add_argument('--internal-full',action='store_true')
    ap.add_argument('--native-core',action='store_true')
    ap.add_argument('--central',action='store_true')
    args=ap.parse_args()
    dest=HERE/'equality.json'
    rows=read(dest) if dest.exists() else {}
    with TemporaryDirectory() as tmp:
        folder=Path(tmp)
        tools=rebuild.masks.compilers(folder)
        for d in args.donors:
            p=DONORS[d]
            offsets=list(range(len(p)-args.length))
            if args.central:
                offsets=[offsets[len(offsets)//2]]
            for j in offsets:
                k=f'{d}-{j}-{args.length}'
                if args.internal_full:
                    k+='-internal'
                if args.native_core:
                    k+='-native'
                prior=rows.get(k,{})
                if prior.get('status') in ('catalogue_complete','new_witness'):
                    continue
                if prior.get('seconds',0)>=args.seconds and prior.get('near')==args.near:
                    continue
                row=search(p[j:j+args.length+1],folder,tools,args.seconds,args.near,
                           args.internal_full,args.native_core)
                rows[k]=row
                print(k,row['status'],len(row['archive_placements']),flush=True)
                save(dest,rows)
                if row['status']=='new_witness':
                    return


if __name__=='__main__':
    main()
