"""Retain two complete archive connectors and restore the third around a new long return."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import groupby
from pathlib import Path
from time import perf_counter
import gzip
import json

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
prior=M/'331-rebuilding-the-longer-return'
read=lambda p:json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())
N=[sum(1<<(v^1<<b) for b in range(8)) for v in range(256)]
def mask(S):
    return sum(1<<x for x in S)

def ball(Q):
    result=Q
    while Q:
        b=Q&-Q
        Q^=b
        result|=N[b.bit_length()-1]
    return result

def tail_options(tip,old):
    paths={(tip,)}
    for j,u in enumerate(old):
        if (u^tip).bit_count()>1:
            continue
        for tail in (old[j:],old[:j+1][::-1]):
            x=tuple(tail) if u==tip else (tip,*tail)
            if len(x)==len(set(x)) and all((tip^v).bit_count()!=1 for v in x[2:]):
                paths.add(x)
    return sorted(paths,key=lambda p:(-len(p),p))

def connected(w,free):
    reached=w
    layer=w
    while layer:
        Q=ball(layer)&free&~reached
        reached|=Q
        layer=Q
    return reached

def bridge(a,b,allowed,budget):
    end=1<<b
    best=None
    nodes=0
    def visit(v,free,path):
        nonlocal nodes,best
        nodes+=1
        if N[v]&end:
            if best is None or len(path)>len(best):
                best=path[:]
            return
        choices=N[v]&free
        remaining=free&~N[v]
        while choices and nodes<budget:
            bit=choices&-choices
            choices^=bit
            w=bit.bit_length()-1
            if not N[w]&end:
                comp=connected(end,remaining)
                if not (N[w]&comp) or (best and len(path)+comp.bit_count()<=len(best)):
                    continue
            else:
                comp=remaining
            visit(w,remaining&comp,path+[w])
    visit(a,allowed,[])
    return best,nodes

def main():
    ap=ArgumentParser()
    ap.add_argument('start',type=int)
    ap.add_argument('stop',type=int)
    ap.add_argument('--nodes',type=int,default=45)
    ap.add_argument('--drop',type=int,default=0)
    ap.add_argument('--tail',type=int,default=2)
    ap.add_argument('--ids',type=int,nargs='+')
    args=ap.parse_args()
    archive=read(M/'330-lengthening-two-returns/sources/return-witness-191-18.json')['vertices']
    parts=[list(g) for _,g in groupby(archive,lambda v:v>>8)]
    paths=read(prior/'maximum-59.json.gz')
    chart=read(prior/'geometry/classification.json.gz')
    old=set(next(g['members'] for g in chart['exchange_components'] if g['first']==chart['old_component']))
    prefix=sum(parts[:6],[])[args.drop:]+[parts[6][0]]
    left=prefix[-1]-256
    fixed_native=mask([v for v in prefix if v<256])
    fixed_far=mask([v-256 for v in prefix if v>=256])
    fixed_interior=set(p for q in (parts[1],parts[3],parts[5]) for p in q[1:-1])
    tail=[v-256 for v in parts[8]]
    out=HERE/'results.json'
    results=read(out) if out.exists() else []
    winner=None
    considered=0
    searched=0
    all_nodes=0
    began=perf_counter()
    indices=args.ids or range(args.start,args.stop)
    for i in indices:
        if i in old:
            continue
        for p in (paths[i],paths[i][::-1]):
            long=mask(p)
            if long&fixed_far:
                continue
            right=p[0]
            for end in tail_options(p[-1],tail)[:args.tail]:
                suffix=[right+256]+p+[v+256 for v in end]
                far=mask([right,*end])
                if (right in end or (N[right]&mask(end)) or (set(end[1:])&set(p))
                    or any((v in fixed_interior or (fixed_native>>v)&1) for v in [right,*end])):
                    continue
                if far&ball(fixed_far):
                    if (far&ball(fixed_far))!=(1<<right) or (fixed_far&ball(far))!=(1<<left):
                        continue
                considered+=1
                allowed=((1<<256)-1)&~(long|fixed_native|far|fixed_far)
                allowed&=~ball((far^(1<<right))|(fixed_far^(1<<left)))
                route,n=bridge(left,right,allowed,args.nodes)
                searched+=int(route is not None)
                all_nodes+=n
                if route is None:
                    continue
                seq=prefix+[v+256 for v in route]+suffix
                if winner is None or len(seq)>len(winner[1]):
                    winner=(i,seq,route,end)
    record=dict(bounds=[args.start,args.stop],ids=args.ids,nodes_per_case=args.nodes,drop=args.drop,
                tails_per_orientation=args.tail,considered=considered,connected=searched,nodes=all_nodes)
    if winner:
        i,p,route,end=winner
        assert len(set(p))==len(p) and all(((v^p[j]).bit_count()==1)==(j==k+1)
               for k,v in enumerate(p) for j in range(k+1,len(p)))
        record.update(long_index=i,edges=len(p)-1,connector_projection=[left,*route,paths[i][0]
                      if p[len(prefix)+len(route)]==paths[i][0]+256 else paths[i][-1]],tail_projection=end)
        if len(p)-1>=max([z.get('edges',0) for z in results]+[0]):
            name='witness-'+str(len(p)-1)+'-'+sha256(bytes(str(p),'ascii')).hexdigest()[:10]+'.json'
            (HERE/name).write_text(json.dumps(dict(vertices=p,edges=len(p)-1,long_index=i,extensions=[42]))+'\n')
            record.update(witness=name)
    record['seconds']=round(perf_counter()-began,4)
    results.append(record)
    out.write_text(json.dumps(results,separators=(',',':'))+'\n')
    print(record)

if __name__=='__main__':
    main()
