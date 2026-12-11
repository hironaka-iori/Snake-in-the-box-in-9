"""Change one retained horizontal corner before rebuilding the missing connector."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import groupby
from time import perf_counter
from splice import HERE,N,ball,bridge,mask,prior,read
import json

def variants(p):
    for j in range(1,len(p)-1):
        a,m,b=p[j-1:j+2]
        corner=a^m^b
        yield j,[corner]
        for bit in (1<<k for k in range(8)):
            if bit in {a^m,m^b}:
                continue
            for middle in (m,corner):
                yield j,[a^bit,middle^bit,b^bit]

def main():
    ap=ArgumentParser()
    ap.add_argument('far_id',type=int)
    ap.add_argument('long',type=int)
    ap.add_argument('gap',type=int)
    ap.add_argument('--nodes',type=int,default=120)
    args=ap.parse_args()
    allp=read(prior/'maximum-59.json.gz')
    source,=[r for f in (HERE.parent/'archive').glob('witness-191*') if (r:=read(f))['far_id']==args.far_id]
    parts=[list(g) for _,g in groupby(source['vertices'],lambda v:v>>8)]
    ix=next(j for j,q in enumerate(parts) if set(q)==set(allp[source['long']]))
    old=parts[ix]
    gap=args.gap
    approaches=[p for p in (allp[args.long],allp[args.long][::-1])
                if (gap==ix-1 or p[0]==old[0]) and (gap==ix+1 or p[-1]==old[-1])]
    out=HERE/'detours.json'
    records=read(out) if out.exists() else []
    best=0
    nodes=0
    counter=0
    start=perf_counter()
    for p in approaches:
        parts[ix]=p
        left,right=parts[gap-1][-1],parts[gap+1][0]
        anchor=(1<<left)|(1<<right)
        native=mask([v for q in parts for v in q if v<256])
        far=mask([v-256 for k,q in enumerate(parts) if k!=gap for v in q if v>=256])
        crossings=mask([q[j] for k,q in enumerate(parts) if q[0]<256
                        for j,side in ((0,-1),(-1,1)) if 0<=k+side<len(parts) and k+side!=gap])
        for k,q in enumerate(parts):
            if k==gap or q[0]<256:
                continue
            base=[v-256 for v in q]
            for j,insert in variants(base):
                a,m,b=base[j-1:j+2]
                new=mask(insert)
                if new & native or ((far^(1<<m)) & ~crossings & native):
                    continue
                exterior=far^mask([a,m,b])
                if ball(new)&exterior:
                    continue
                fixed_far=(far^(1<<m))|new
                if anchor&ball(fixed_far):
                    continue
                allowed=((1<<256)-1)&~(native|ball(fixed_far)|anchor)
                route,n=bridge(left,right,allowed,args.nodes)
                counter+=1
                nodes+=n
                if route is None:
                    continue
                modified=parts[:]
                modified[k]=q[:j]+[256+v for v in insert]+q[j+1:]
                modified[gap]=[256+v for v in [left,*route,right]]
                seq=sum(modified,[])
                if len(seq)-1>best:
                    assert len(set(seq))==len(seq) and all(((s^seq[t]).bit_count()==1)==(t==i+1)
                               for i,s in enumerate(seq) for t in range(i+1,len(seq)))
                    best=len(seq)-1
                    winner=dict(edges=best,changed_far_run=k,removed=m+256,inserted=[256+v for v in insert],
                                connector=modified[gap],vertices=seq)
    row=dict(far_id=args.far_id,long_index=args.long,gap=gap,admissible=counter,nodes=nodes,
             nodes_per_case=args.nodes,seconds=round(perf_counter()-start,4))
    if best:
        seq=winner.pop('vertices')
        row.update(winner)
        if best>=max([z.get('edges',0) for z in records]+[186]):
            name='witness-'+str(best)+'-'+sha256(bytes(str(seq),'ascii')).hexdigest()[:10]+'.json'
            (HERE/name).write_text(json.dumps(dict(vertices=seq,edges=best,long_index=args.long,extensions=[42]))+'\n')
            row['file']=name
    records.append(row)
    out.write_text(json.dumps(records,separators=(',',':'))+'\n')
    print({k:v for k,v in row.items() if k!='connector'})

if __name__=='__main__':
    main()
