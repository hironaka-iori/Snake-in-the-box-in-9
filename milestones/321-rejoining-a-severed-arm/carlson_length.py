"""Optimise a Q9 snake containing the entire prescribed eight-dimensional path."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import json
import subprocess
import sys
from carlson import HERE, check, uncontacted, returns

G = returns.G


def formula(run, holes, ports, upper_tips, populations, endpoints, cycles):
    upper = set(run) | set(holes)
    vertical = set(holes) | set(ports)
    f = G.Formula()
    chosen = {v:f.variable() for v in range(256) if v not in upper or v in vertical}
    for v in sorted(vertical):
        f.clauses.append([chosen[v]])
    upper_counts = Counter(v.bit_count()%2 for v in upper)
    forced = Counter(v.bit_count()%2 for v in upper_tips)
    optional = {}
    for q in (0,1):
        sites = [v for v in chosen if (v.bit_count()%2)^1 == q]
        f.exactly([chosen[v] for v in sites], populations[q]-upper_counts[q])
        remaining = endpoints[q]-forced[q]
        if remaining:
            optional.update({v:f.variable() for v in sites})
            f.exactly([optional[v] for v in sites],remaining)
    for v,x in chosen.items():
        prior = int(v in vertical)
        neighbours = [chosen[v^(1<<i)] for i in range(8) if v^(1<<i) in chosen]
        if v in optional:
            t = optional[v]
            f.clauses.append([-t,x])
            G.bounds(f,neighbours,1-prior,2-prior,[-x])
            G.bounds(f,neighbours,0,1-prior,[-t])
            G.bounds(f,neighbours,2-prior,len(neighbours),[-x,t])
        else:
            G.bounds(f,neighbours,2-prior,2-prior,[-x])
    G.face_bounds(f,chosen)
    returns.face_four(f,chosen,upper)
    for cycle in cycles:
        ring=set(cycle)
        assert all(len(set(returns.N[v])&ring)==2 for v in ring)
        f.clauses.append([-chosen[v-256] for v in sorted(ring) if v>=256])
    return f,chosen


def decide(run, holes, ports, tips, populations, endpoints, scratch, native, seconds, pin=None):
    stop=monotonic()+seconds
    cycles=[]
    while True:
        f,chosen=formula(run,holes,ports,tips,populations,endpoints,cycles)
        if pin is not None:
            f.clauses.append([chosen[pin]])
        cnf,trace=scratch/'case.cnf',scratch/'case.lrat'
        trace.unlink(missing_ok=True)
        h=f.save(cnf)
        result=dict(cnf_sha256=h,cycles=cycles,clauses=len(f.clauses))
        try:
            sol=subprocess.run([str(G.SOLVER),'-q','--seed=1','--lrat','--no-binary',
                                str(cnf),str(trace)],capture_output=True,timeout=max(.02,stop-monotonic()))
        except subprocess.TimeoutExpired:
            return dict(**result,status='open',cutoff=seconds)
        if sol.returncode==20:
            assert b's UNSATISFIABLE' in sol.stdout
            dest=HERE/'return-proofs'/(h+'.lrat.gz')
            dest.parent.mkdir(exist_ok=True)
            raw,untrimmed=scratch/'trim.lrat',scratch/'untrimmed.lrat.gz'
            spool=scratch/'hints.bin'
            returns.rebuild.masks.p.joins.archive(trace,untrimmed)
            subprocess.run([str(native[1]),str(len(f.clauses)),str(untrimmed),str(spool),str(raw)],
                           check=True,capture_output=True,timeout=100)
            spool.unlink()
            proof_hash=returns.rebuild.masks.p.joins.archive(raw,dest)
            replay=returns.rebuild.masks.p.check_proof(cnf,dest,native[0])
            return dict(**result,status='excluded',proof=dest.name,raw_sha256=proof_hash,replay=replay)
        if sol.returncode!=10:
            raise RuntimeError((sol.returncode,sol.stderr))
        values={int(t) for line in sol.stdout.splitlines() if line.startswith(b'v ') for t in line.split()[1:]}
        sites=set(run)|set(holes)|{v+256 for v,x in chosen.items() if x in values}
        assert len(sites)==sum(populations)
        path,extra=returns.walk(sites)
        if extra:
            cycles.extend(extra)
            continue
        check(path)
        assert any(path[i:i+len(run)] in (run,run[::-1]) for i in range(len(path)-len(run)+1))
        return dict(**result,status='witness',path=path)


def main(edges,seconds):
    case= json.loads((HERE/'carlson-192.json').read_bytes())
    run,voids=case['donor'],case['holes']
    tips=(run[0],run[-1])
    record=HERE/f'carlson-{edges}.json'
    data=json.loads(record.read_bytes()) if record.exists() else dict(edges=edges,decisions={})
    if any(d['status']=='witness' for d in data['decisions'].values()):
        return
    with TemporaryDirectory() as raw:
        scratch=Path(raw)
        native=returns.rebuild.masks.compilers(scratch)
        for used in (2,1):
            for ports in combinations(tips,used):
                for n in range(used+1):
                    for holes in combinations(voids,n):
                        upper_tips=(set(tips)-set(ports))|set(holes)
                        for q in range(1 if edges%2 else 2):
                            endpoints=([1,1] if edges%2 else ([2,0] if q==0 else [0,2]))
                            populations=[(edges+1)//2+int(not edges%2 and k==q) for k in (0,1)]
                            tag='.'.join(map(str,ports))+'/'+'.'.join(map(str,holes))+'/'+str(q)
                            if data['decisions'].get(tag,{}).get('status') in ('excluded','parity','terminal-bound','witness'):
                                continue
                            forced=Counter(v.bit_count()%2 for v in upper_tips)
                            if used==1 and edges>188:
                                result=dict(status='terminal-bound')
                            elif any(forced[k]>endpoints[k] for k in (0,1)):
                                result=dict(status='parity')
                            else:
                                result=decide(run,holes,ports,upper_tips,populations,endpoints,scratch,native,seconds)
                            data['decisions'][tag]=result
                            returns.save(record,data)
                            print(edges,tag,result['status'],flush=True)
                            if result['status']=='witness':
                                return

if __name__=='__main__':
    main(int(sys.argv[1]),int(sys.argv[2]))
