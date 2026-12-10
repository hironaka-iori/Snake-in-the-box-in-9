"""Find a longer concrete path by retaining a sampled set of sites of the current witness."""
from argparse import ArgumentParser
from itertools import groupby
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from time import monotonic
import json
import subprocess
from construct import HERE,read,validate
from return_search import encode,short_cycles,G,interval


def search(stem,seconds,each,seed):
    source=read(HERE/stem); p=source['vertices']
    core=source['native_window']; rng=Random(seed); start=monotonic()
    native=[list(g) for k,g in groupby(p,key=lambda v:v>>8) if k==0]
    trip,=[r for r in native if r not in (core,core[::-1])]
    bridges=short_cycles(core,trip)
    attempts=[]; best=list(p); cycles=[]
    with TemporaryDirectory() as raw:
        cnf=Path(raw)/'repair.cnf'
        while monotonic()-start < seconds:
            i=len(attempts)
            target=(len(best) if i%7 else 192)
            if target< len(best):target=len(best)
            # Adjacent lengths handle both endpoint-colour cases.
            parity=(i//2)%2
            f,far=encode(core,trip,target,parity,cycles,bridges)
            sites=[x-256 for x in best if x>=256]
            anchor=rng.sample(sites,len(sites)*(2+i%5)//10)
            for v in anchor:f.clauses.append([far[v]])
            f.save(cnf)
            timeout=min(each,seconds-(monotonic()-start))
            if timeout<=0: break
            rec=dict(target=target,majority=parity,pins=len(anchor)); attempts.append(rec)
            try:
                res=subprocess.run([str(G.SOLVER),'-q','--seed='+str(i+seed),str(cnf)],capture_output=True,timeout=timeout)
            except subprocess.TimeoutExpired:
                rec['outcome']='open';continue
            if res.returncode==20:
                rec['outcome']='pinned instance unsatisfiable';continue
            if res.returncode!=10: raise RuntimeError((res.returncode,res.stderr))
            true={int(v) for line in res.stdout.splitlines() if line.startswith(b'v ') for v in line.split()[1:]}
            occupied=set(core+trip)|{256+v for v,t in far.items() if t in true}
            q,extra=interval.walk(occupied)
            if extra:
                cycles.extend(extra);rec['outcome']='disconnected';continue
            assert len(q)==target+1
            runs=validate(q,core);rec['outcome']='witness';best=q
            print('SAT constructive witness',target,runs,flush=True)
    output=dict(source=stem,seed=seed,seconds=seconds,each=each,elapsed=monotonic()-start,
                attempts=attempts,edges=len(best)-1,vertices=best,facet_runs=validate(best,core),
                candidate_pairs=len(best)*(len(best)-1)//2)
    name=HERE/('sat-'+stem)
    if not name.exists() or read(name)['edges']<=len(best)-1:
        name.write_text(json.dumps(output,separators=(',',':'))+'\n')
    print('SAT repair',len(attempts),'attempts; best',len(best)-1,flush=True)


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('stem');parser.add_argument('--seconds',type=int,default=45)
    parser.add_argument('--each',type=float,default=2);parser.add_argument('--seed',type=int,default=323)
    args=parser.parse_args();search(args.stem,args.seconds,args.each,args.seed)
