"""Enumerate the occupied native facet and solve for the other facet."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import json
import subprocess
from windows import HERE,M,DONORS,OLD,check,interval,match,middle_runs,patterns,read,rebuild,returns,save,shape
from middles import uncontacted

G=interval.G


def canonical(run, extra):
    candidates=[]
    for path in (run,run[::-1]):
        steps=tuple((a^b).bit_length()-1 for a,b in zip(path,path[1:]))
        axes=tuple(dict.fromkeys(steps))
        assert len(axes)==8
        def point(v):
            v ^= path[0]
            return sum(1<<j for j,a in enumerate(axes) if (v>>a)&1)
        canonical_run=tuple(map(point,path))
        others=tuple(sorted(map(point,extra)))
        candidates.append((canonical_run,others))
    return min(candidates)


def linear_sites(extras):
    neighbours={u:{v for v in extras if (u^v).bit_count()==1} for u in extras}
    if any(len(adj)>2 for adj in neighbours.values()):
        return False
    left=set(extras)
    while left:
        tips={v for v in left if len(neighbours[v]&left)<2}
        if not tips:
            return False
        left-=tips
    return True


@lru_cache(maxsize=5000)
def subsets(holes):
    found=[]
    for n in range(len(holes)+1):
        for extras in combinations(holes,n):
            if linear_sites(extras):
                found.append(extras)
    return found


def chambers(core, prior):
    masks={}
    inherited={}
    excluded_parity=0
    for run in middle_runs(core):
        inherited_case=match(run,prior)
        if inherited_case:
            inherited[shape(run).hex()]=inherited_case
            continue
        holes=tuple(uncontacted(run))
        for extra in subsets(holes):
            canonical_run,others=canonical(run,extra)
            occupied=set(others)|set(canonical_run)
            ident=sha256(bytes(sorted(occupied))).hexdigest()[:24]
            if ident in masks:
                continue
            singleton=[v for v in others if all((v^x).bit_count()!=1 for x in others)]
            if len(singleton)>2 or len({x.bit_count()%2 for x in singleton})>1:
                excluded_parity+=1
                continue
            masks[ident]=dict(run=canonical_run,other=others,occupied=sorted(occupied))
    return masks,inherited,excluded_parity


def facets_formula(mask,parity,cycles,pins=(),connect=False,archive_cap=False):
    occupied=set(mask['occupied'])
    degree={v:sum((v^(1<<b)) in occupied for b in range(8)) for v in occupied}
    assert max(degree.values())<=2
    f=G.Formula()
    far={v:f.variable() for v in range(256) if degree.get(v,-1)<2}
    singleton=0
    native_tips=[]
    for v in sorted(occupied):
        d=degree[v]
        if d==0:
            assert v.bit_count()%2==parity
            singleton+=1
            f.clauses.append([far[v]])
        elif d==1:
            if v.bit_count()%2==parity:
                native_tips.append(-far[v])
            else:
                f.clauses.append([far[v]])
    for q in (0,1):
        count=96+int(parity==q)-sum(v.bit_count()%2==q for v in occupied)
        f.exactly([x for v,x in far.items() if v.bit_count()%2!=q],count)
    tip={v:f.variable() for v in far if v.bit_count()%2!=parity}
    f.exactly(list(tip.values())+native_tips,2-singleton)
    for v,x in far.items():
        adjacent=[far[v^(1<<b)] for b in range(8) if v^(1<<b) in far]
        previous=int(v in occupied)
        if v in tip:
            flag=tip[v]
            f.clauses.append([-flag,x])
            G.bounds(f,adjacent,1-previous,2-previous,[-x])
            G.bounds(f,adjacent,0,1-previous,[-flag])
            G.bounds(f,adjacent,2-previous,len(adjacent),[-x,flag])
        else:
            G.bounds(f,adjacent,2-previous,2-previous,[-x])
    G.face_bounds(f,far)
    returns.face_four(f,far,occupied)
    if connect:
        # Every non-singleton native component has to meet the opposite facet.
        left=set(occupied)
        while left:
            queue=[min(left)]
            left.remove(queue[0])
            for v in queue:
                for b in range(8):
                    w=v^(1<<b)
                    if w in left:
                        left.remove(w)
                        queue.append(w)
            if len(queue)>1:
                f.clauses.append([far[v] for v in sorted(queue) if degree[v]==1])
    if archive_cap:
        from equality import placements
        cohorts=set()
        for sites in placements(list(mask['run'])):
            for q in (0,1):
                cohorts.add(tuple(v for v in sites if v.bit_count()%2==q))
        for cohort in sorted(cohorts):
            assert len(cohort)==96
            f.at_most([far[v-256] for v in cohort if v>=256 and v-256 in far],
                      92-sum(v in occupied for v in cohort))
    for cycle in cycles:
        ring=set(cycle)
        assert all(len(set(interval.N[v])&ring)==2 for v in ring)
        f.clauses.append([-far[v-256] for v in sorted(ring) if v>=256])
    for v,chosen in pins:
        if v in far:
            f.clauses.append([far[v] if chosen else -far[v]])
        elif chosen:
            f.clauses.append([])
    return f,far


def solve(mask,parity,scratch,native,seconds,pins=(),connect=False,archive_cap=False):
    degree0=[v for v in mask['occupied'] if all((v^w).bit_count()!=1 for w in mask['occupied'])]
    if any(v.bit_count()%2!=parity for v in degree0) or len(degree0)>2:
        return dict(status='parity',singleton=degree0,parity=parity)
    stop=monotonic()+seconds
    cuts=[]
    while True:
        f,chosen=facets_formula(mask,parity,cuts,pins,connect,archive_cap)
        cnf,trace=scratch/'mask.cnf',scratch/'mask.lrat'
        trace.unlink(missing_ok=True)
        h=f.save(cnf)
        result=dict(parity=parity,cnf_sha256=h,clauses=len(f.clauses),cycles=cuts,seconds=seconds)
        if pins:
            result['pins']=pins
        if connect:
            result['native_components_cross']=True
        if archive_cap:
            result['archive_parity_cap']=92
        try:
            sol=subprocess.run([str(G.SOLVER),'-q','--seed=1','--lrat','--no-binary',
                                str(cnf),str(trace)],capture_output=True,timeout=max(.02,stop-monotonic()))
        except subprocess.TimeoutExpired:
            return dict(**result,status='open')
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
            return dict(**result,status='excluded',proof=dest.name,raw_sha256=digest,replay=replay)
        if sol.returncode!=10 or b's SATISFIABLE' not in sol.stdout:
            raise RuntimeError((sol.returncode,sol.stderr))
        values={int(t) for line in sol.stdout.splitlines() if line.startswith(b'v ') for t in line.split()[1:]}
        sites=set(mask['occupied'])|{v+256 for v,x in chosen.items() if x in values}
        assert len(sites)==193
        path,extra=interval.walk(sites)
        if extra:
            cuts.extend(extra)
            continue
        check(path)
        core=list(mask['run'])
        assert any(path[i:i+len(core)] in (core,core[::-1]) for i in range(len(path)-len(core)+1))
        save(HERE.parent/'longer-snake.json',dict(edges=192,vertices=path))
        return dict(**result,status='witness',path=path)


def classification(windows, masks, direct):
    settled=dict(OLD)
    for key,row in direct.items():
        if row.get('transfer') or all(row['cases'].get(str(q),{}).get('status')=='excluded' for q in (0,1)):
            settled[key]=row['core']
    for key,r in windows.items():
        if r.get('complete'):
            settled['facet-'+key]=r['core']
    return settled


def main():
    ap=ArgumentParser()
    ap.add_argument('lengths',type=int,nargs='+')
    ap.add_argument('--seconds',type=int,default=4)
    ap.add_argument('--limit',type=int,default=100000)
    ap.add_argument('--central',action='store_true')
    ap.add_argument('--connected',action='store_true')
    ap.add_argument('--archive-cap',action='store_true')
    ap.add_argument('--donors',nargs='+',type=int,default=sorted(DONORS))
    args=ap.parse_args()
    dest=HERE/'facet-cases.json'
    rows=read(dest) if dest.exists() else {}
    out=HERE/'facet-windows.json'
    windows=read(out) if out.exists() else {}
    direct=read(HERE/'decisions.json') if (HERE/'decisions.json').exists() else {}
    settled=classification(windows,rows,direct)
    queries=0
    with TemporaryDirectory() as raw:
        scratch=Path(raw)
        native=rebuild.masks.compilers(scratch)
        for length in args.lengths:
            for d in args.donors:
                donor=DONORS[d]
                offsets=list(range(len(donor)-length))
                if args.central:
                    offsets=[offsets[len(offsets)//2]]
                for k in offsets:
                    key=f'{d}-{k}-{length}'
                    core=donor[k:k+length+1]
                    if windows.get(key,{}).get('complete'):
                        continue
                    hit=match(core,patterns(settled))
                    if hit:
                        windows[key]=dict(core=core,transfer=hit,complete=True)
                        settled['facet-'+key]=core
                        save(out,windows)
                        continue
                    catalogue=patterns(settled)
                    masks,inherited,invalid=chambers(core,catalogue)
                    closed=True
                    for ident,mask in masks.items():
                        data=rows.setdefault(ident,dict(occupied=mask['occupied'],run=mask['run'],other=mask['other'],cases={}))
                        assert list(data['occupied'])==list(mask['occupied'])
                        for p in (0,1):
                            prior=data['cases'].get(str(p),{})
                            if prior.get('status') in ('excluded','parity','witness'):
                                continue
                            if prior.get('status')=='open' and prior['seconds']>=args.seconds and (
                                    not args.connected or prior.get('native_components_cross')) and (
                                    not args.archive_cap or prior.get('archive_parity_cap')):
                                closed=False
                                continue
                            if queries>=args.limit:
                                return
                            queries+=1
                            case=solve(mask,p,scratch,native,args.seconds,connect=args.connected,
                                       archive_cap=args.archive_cap)
                            data['cases'][str(p)]=case
                            if case['status']=='open':
                                closed=False
                            print(key,ident,p,case['status'],flush=True)
                            save(dest,rows)
                            if case['status']=='witness':
                                return
                    windows[key]=dict(core=core,complete=closed,occupancies=sorted(masks),
                                      inherited_runs=inherited,incompatible_singletons=invalid)
                    if closed:
                        settled['facet-'+key]=core
                    save(out,windows)
                    print('Finished',key,len(masks),len(inherited),closed,flush=True)

if __name__=='__main__':
    main()
