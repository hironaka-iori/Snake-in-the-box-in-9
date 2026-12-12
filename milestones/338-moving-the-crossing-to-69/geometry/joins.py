"""Replace a broken opposite interval after moving a single mandatory crossing."""
from itertools import combinations
from collections import Counter
from change import catalogue,mask,vertices,N,ALL_FAR,valid_order,ROUND,PRIOR,HERE,M,read
import json


def pieces(occupied):
    left=occupied
    parts=[]
    while left:
        start=left&-left
        component=start
        while start:
            x=start&-start
            start^=x
            add=N[x.bit_length()-1]&left&~component
            component|=add
            start|=add
        left^=component
        order=valid_order(component) if component.bit_count()>1 else [component.bit_length()-1]
        parts.append((component,order))
    return parts


def trims(p,ports):
    for k,v in enumerate(p):
        if v<256:return
        yield p[k:]
        if v in ports:return


def connect(p,q,threshold,limit):
    u,v=p[0],q[0]
    used=mask(p+q)
    interior=used^(1<<u)^(1<<v)
    free=ALL_FAR&~used
    for x in vertices(interior):
        free&=~N[x]
    need=threshold+1-len(p)-len(q)
    if free.bit_count()<need:return
    stack=[(u,free,[])]
    while stack and limit:
        limit-=1
        x,available,path=stack.pop()
        if N[x]>>v&1:
            if len(path)>=need:
                yield p[::-1]+path+q
            continue
        options=N[x]&available
        after=available^options
        if len(path)+1+after.bit_count()<need:continue
        for w in vertices(options):
            stack.append((w,after,path+[w]))


def choices(file,t,rows,limit):
    far={v for v in read(file)['vertices'] if v>=256}
    for i,r in rows.items():
        pair=r['pairs'][3]
        if t not in pair:continue
        u=t^pair[0]^pair[1]
        ports={v+256 for v in (*pair,161,178)}
        force=(far&{v+256 for v in r['native']})-ports-{292,298,389,457}
        contacts=set(vertices(N[u+256]&mask(far-force)))
        if len(force)+max(0,len(contacts)-1)>limit:continue
        for keep in sorted(contacts)+[None]:
            dropped=force|(contacts-{keep})
            if dropped&ports:continue
            s=mask((far-dropped)|ports|r['native'])
            if any((N[v]&s).bit_count()>2 for v in ports):continue
            if any((N[v]&s).bit_count()>2 for v in vertices(s)):continue
            parts=pieces(s)
            # Preserve exactly two components with native sites. Others may be discarded.
            chains=[order for sites,order in parts if sites&~ALL_FAR]
            if len(chains)==2 and all(chains):
                yield i,ports,chains


def search(file,t,rows,limit,level):
    best={}
    for i,ports,(a,b) in choices(file,t,rows,limit):
        for s in (a,a[::-1]):
            for r in (b,b[::-1]):
                for p in trims(s,ports):
                    for q in trims(r,ports):
                        for word in connect(p,q,level,500):
                            if len(word)>len(best.get(i,[])):best[i]=word
    return best


def main():
    rows=catalogue()
    donors=[(ROUND/'witness-184-44c8d7c0534c.json',26),(ROUND/'witness-184-d2e2012fedaf.json',122),
            (PRIOR/'geometry/other-tip-1673.json',26),(PRIOR/'geometry/other-tip-2858.json',122)]
    donors+=[(M/'334-rebuilding-all-long-returns/near'/f'witness-189-13-34-archive-{k}.json',t)
             for k,t in ((245,26),(1225,26),(1936,26),(1227,122))]
    for file,t in donors:
        best=search(file,t,rows,5,180)
        print(file.name,[(i,len(w)-1) for i,w in best.items()],flush=True)
        for i,w in best.items():
            assert len(set(w))==len(w)
            assert all(((v^w[j]).bit_count()==1)==(j==k+1) for k,v in enumerate(w) for j in range(k+1,len(w)))
            out=HERE/f'bridged-{i}.json'
            if not out.exists() or read(out)['edges']<len(w)-1:
                out.write_text(json.dumps(dict(edges=len(w)-1,vertices=w,index34=i,source=file.name),
                                          separators=(',',':'))+'\n')


if __name__=='__main__':
    main()
