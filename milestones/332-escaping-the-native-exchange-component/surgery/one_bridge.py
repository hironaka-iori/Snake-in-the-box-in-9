"""Replace a single full opposite connector, keeping every other archived far run."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import groupby
from time import perf_counter
from splice import HERE,N,ball,bridge,mask,prior,read
import json

def main():
    ap=ArgumentParser()
    ap.add_argument('far_id',type=int)
    ap.add_argument('start',type=int)
    ap.add_argument('stop',type=int)
    ap.add_argument('--nodes',type=int,default=120)
    ap.add_argument('--ids',type=int,nargs='+')
    args=ap.parse_args()
    chart=read(prior/'geometry/classification.json.gz')
    old=set(next(g['members'] for g in chart['exchange_components'] if g['first']==chart['old_component']))
    paths=read(prior/'maximum-59.json.gz')
    source,=[r for f in (HERE.parent/'archive').glob('witness-191*') if (r:=read(f))['far_id']==args.far_id]
    parts=[list(g) for _,g in groupby(source['vertices'],lambda v:v>>8)]
    ix=next(j for j,p in enumerate(parts) if set(p)==set(paths[source['long']]))
    old_long=parts[ix]
    out=HERE/'one-bridge.json'
    results=read(out) if out.exists() else []
    best=0
    nodes=0
    eligible=0
    computed=0
    complete=0
    start=perf_counter()
    for j in range(1,len(parts)-1):
        if parts[j][0]<256:
            continue
        native=mask([v for k,p in enumerate(parts) if k!=ix for v in p if v<256])
        other_far=mask([v-256 for k,p in enumerate(parts) if k!=j for v in p if v>=256])
        for i in (args.ids or range(args.start,args.stop)):
            if i in old or mask(paths[i])&(other_far&~mask([old_long[0],old_long[-1]])):
                continue
            for p in (paths[i],paths[i][::-1]):
                if j!=ix-1 and p[0]!=old_long[0]:
                    continue
                if j!=ix+1 and p[-1]!=old_long[-1]:
                    continue
                target=parts[:]
                target[ix]=p
                a,b=target[j-1][-1],target[j+1][0]
                # The fixed far fragments are chordless by construction. New
                # port copies must meet no retained far vertex, except each other.
                anchor=(1<<a)|(1<<b)
                if anchor&ball(other_far):
                    continue
                fixed=native|mask(p)
                allowed=((1<<256)-1)&~(fixed|ball(other_far)|anchor)
                eligible+=1
                route,n=bridge(a,b,allowed,args.nodes)
                nodes+=n
                complete+=n<args.nodes
                if route is None:
                    continue
                computed+=1
                target[j]=[256+v for v in [a,*route,b]]
                seq=sum(target,[])
                length=len(seq)-1
                if length>best:
                    assert len(set(seq))==len(seq) and all(((v^seq[t]).bit_count()==1)==(t==k+1)
                               for k,v in enumerate(seq) for t in range(k+1,len(seq)))
                    best=length
                    winner=dict(long_index=i,connector_index=j,edges=length,
                                old_connector=parts[j],new_connector=target[j])
                    if length>=max([r.get('edges',0) for r in results]+[181]) or (args.ids and length>=181):
                        name='witness-'+str(length)+'-'+sha256(bytes(str(seq),'ascii')).hexdigest()[:10]+'.json'
                        (HERE/name).write_text(json.dumps(dict(edges=length,long_index=i,
                             vertices=seq,extensions=[42]))+'\n')
                        winner['file']=name
    row=dict(far_id=args.far_id,old_long=source['long'],bounds=[args.start,args.stop],ids=args.ids,
             budget=args.nodes,nodes=nodes,admissible=eligible,connected=computed,
             completed_below_node_budget=complete,seconds=round(perf_counter()-start,4))
    if best:
        row.update(winner)
    results.append(row)
    out.write_text(json.dumps(results,separators=(',',':'))+'\n')
    print({k:v for k,v in row.items() if k not in ('old_connector','new_connector')})

if __name__=='__main__':
    main()
