"""Enumerate all third connectors from the fixed path fragments by a second recurrence."""
from argparse import ArgumentParser
from collections import Counter
from itertools import groupby
from time import perf_counter
from splice import HERE,prior,read
import json

def main():
    ap=ArgumentParser()
    ap.add_argument('far_id',type=int)
    arg=ap.parse_args()
    data=read(prior/'geometry/classification.json.gz')
    old=set(next(g['members'] for g in data['exchange_components'] if g['first']==data['old_component']))
    maxima=read(prior/'maximum-59.json.gz')
    source,=[r for f in (HERE.parent/'archive').glob('witness-191*') if (r:=read(f))['far_id']==arg.far_id]
    parts=[list(g) for _,g in groupby(source['vertices'],lambda v:v>>8)]
    A=[{v^(1<<i) for i in range(9)} for v in range(512)]
    ix=next(k for k,p in enumerate(parts) if set(p)==set(maxima[source['long']]))
    begin=perf_counter()
    counts=Counter()
    winning=[]
    for gap in range(1,len(parts)-1):
        if parts[gap][0]<256:
            continue
        far={v for k,p in enumerate(parts) if k!=gap for v in p if v>=256}
        for i,p in enumerate(maxima):
            if i in old or any(v+256 in far for v in p[1:-1]):
                continue
            for w in (p,p[::-1]):
                trial=parts[:]
                trial[ix]=w
                left=sum(trial[:gap],[]);right=sum(trial[gap+1:],[])
                left.append(left[-1]+256)
                right.insert(0,right[0]+256)
                occupied=set(left+right)
                if len(occupied)!=len(left)+len(right):
                    continue
                if any(v not in A[u] for block in (left,right) for u,v in zip(block,block[1:])):
                    continue
                a,b=left[-1],right[0]
                degree_sum=sum(len(A[v]&occupied) for v in occupied)
                expected=2*(len(occupied)-2+int(b in A[a]))
                if degree_sum!=expected:
                    continue
                available={v for v in range(256,512) if v not in occupied and
                           not (A[v]&(occupied-{a,b}))}
                lens=[]
                def step(path):
                    u=path[-1]
                    if b in A[u]:
                        lens.append(len(occupied)+len(path)-2)
                        return
                    for v in (available&A[u])-set(path):
                        if not A[v].intersection(path[:-1]):
                            step(path+[v])
                step([a])
                counts.update(lens)
                if lens:
                    winning.append((max(lens),i,gap,len(lens)))
    out=HERE/'one-bridge-replay.json'
    report=read(out) if out.exists() else {}
    report[str(arg.far_id)]=dict(choices=sorted(winning,reverse=True),
        counts_by_edges=dict(sorted(counts.items())),maximum=max(counts),seconds=round(perf_counter()-begin,4))
    out.write_text(json.dumps(report,indent=2)+'\n')
    print(arg.far_id,len(winning),sum(counts.values()),max(counts),report[str(arg.far_id)]['seconds'])

if __name__=='__main__':
    main()
