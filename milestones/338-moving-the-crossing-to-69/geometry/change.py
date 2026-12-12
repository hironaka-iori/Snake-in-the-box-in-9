"""Choose a new partner for 26 or 122 and reconstruct old-far neighbourhoods."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import json
import sys
from verify import M,ROUND,PRIOR,PREVIOUS,HERE,read,verify_path,R331

sys.path.insert(0,str(M/'334-rebuilding-all-long-returns/near'))
from repair import mask,vertices,N,valid_order,may_add,TWOBALL,ALL_FAR


def solve(near,ports,far,u,allow,goal):
    fixed=mask(near|ports)
    force={v+256 for v in near if (N[v]&fixed).bit_count()>=2 and v+256 in far and v+256 not in ports}
    contacts=set(vertices(N[u+256]&mask(far-force)))
    budget=allow-len(force)-max(0,len(contacts)-1)
    if budget<0:return [],Counter(initial_excess=1)
    extra=sorted(far-ports-force-contacts)
    options=sorted(contacts)+[None]
    base=fixed|mask(far-force)
    fresh=ALL_FAR&~mask(far|ports)
    counts=Counter()
    paths=[]
    for keep in options:
        dropped=contacts-{keep}
        if dropped&ports:continue
        spare=allow-len(force)-len(dropped)
        initial=base^mask(dropped)
        origin=mask(v for v in vertices(fresh) if may_add(v,initial))
        bad=mask(v for v in vertices(initial) if (N[v]&initial).bit_count()>2)
        for n in range(spare+1):
            for drop in combinations(extra,n):
                counts['trials']+=1
                occupied=initial^mask(drop)
                if any((N[v]&occupied).bit_count()>2 for v in vertices(occupied&bad)):continue
                affected=0
                for v in drop:affected|=TWOBALL[v]
                candidates=origin|mask(v for v in vertices(affected&fresh&~origin) if may_add(v,occupied))
                need=goal+1-occupied.bit_count()
                if candidates.bit_count()<need:continue
                for k in range(max(0,need),candidates.bit_count()+1):
                    for added in combinations(list(vertices(candidates)),k):
                        counts['subsets']+=1
                        p=valid_order(occupied|mask(added))
                        if p:paths.append(p)
    return paths,counts


def catalogue():
    a,b=read(R331/'census.json')['fixed']
    short,=read(R331/'maximum-18.json.gz')
    fixed=set(a+b+short+[42])
    paths=read(PREVIOUS/'paths-34.json.gz')
    rows={}
    for j,p in enumerate(paths):
        if not {26,122}&{p[0],p[-1]} or {69,82,88}&{p[0],p[-1]}:continue
        assert 82 in p[1:-1]
        rows[j]=dict(native=fixed|set(p),pairs=((36,42),(133,201),(161,178),(p[0],p[-1])))
    return rows


def explore(f,t,rows,limit,target):
    far={v for v in read(f)['vertices'] if v>=256}
    summary=Counter()
    winners=[]
    for i,r in rows.items():
        pair=r['pairs'][3]
        if t not in pair:continue
        u=t^pair[0]^pair[1]
        ports={v+256 for v in (*pair,161,178)}
        paths,stats=solve(r['native'],ports,far,u,limit,target)
        summary.update(stats)
        for p in paths:
            winners.append(dict(index34=i,edges=len(p)-1,vertices=p,source=f.name,
                                deleted=sorted(far-set(p)),added=sorted({v for v in p if v>=256}-far)))
    return summary,winners
