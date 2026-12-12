"""Rebuild the far facet after a small number of old-site omissions, with any additions."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
import json
from scan import HERE,G,read,checked

ALL_FAR=((1<<256)-1)<<256
N=[sum(1<<(v^(1<<j)) for j in range(9)) for v in range(512)]
TWOBALL=[N[v]|sum(1<<(v^(1<<i)^(1<<j)) for i in range(9) for j in range(i+1,9)) for v in range(512)]


def mask(s): return sum(1<<u for u in s)


def vertices(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b


def valid_order(s):
    ends=[]
    for v in vertices(s):
        degree=(N[v]&s).bit_count()
        if degree==1:ends.append(v)
        if degree not in (1,2) or len(ends)>2:return None
    if len(ends)!=2:return None
    p=[ends[0]];prev=0
    while p[-1]!=ends[1]:
        w=N[p[-1]]&s&~prev
        prev=1<<p[-1]
        p.append(w.bit_length()-1)
    return p if len(p)==s.bit_count() else None


def may_add(u,p):
    a=N[u]&p
    return a.bit_count()<=2 and all((N[v]&p).bit_count()<2 for v in vertices(a))


def solve(near,ports,far,allow,goal):
    fixed=mask(near|ports)
    base=fixed|mask(far)
    # A native interior cannot have an occupied crossing mirror.
    force={v+256 for v in near if (N[v]&fixed).bit_count()>=2 and v+256 in far and v+256 not in ports}
    extra=sorted(far-ports-force)
    if len(force)>allow:return [],dict(trials=0,candidate_subsets=0)
    p0=base^mask(force)
    fresh=ALL_FAR&~base
    origin=mask(u for u in vertices(fresh) if may_add(u,p0))
    bad=mask(v for v in vertices(p0) if (N[v]&p0).bit_count()>2)
    paths=[]
    trials=subsets=0
    for k in range(allow-len(force)+1):
        for dropped in combinations(extra,k):
            trials+=1
            d=mask(dropped)
            p=p0^d
            if any((N[v]&p).bit_count()>2 for v in vertices(bad&p)):continue
            affected=0
            for v in dropped:affected|=TWOBALL[v]
            eligible=origin|mask(u for u in vertices(affected&fresh&~origin) if may_add(u,p))
            if (p|eligible).bit_count()<=goal:continue
            add=eligible
            while True:
                if (p|add).bit_count()>goal:
                    subsets+=1
                    q=valid_order(p|add)
                    if q:
                        checked(q,9);paths.append(q)
                if add==0:break
                add=(add-1)&eligible
    return paths,dict(trials=trials,candidate_subsets=subsets)


def main():
    ap=ArgumentParser()
    ap.add_argument('--omissions',type=int,required=True)
    ap.add_argument('--family',choices=('13-34','12-35'))
    ap.add_argument('--max-short',action='store_true')
    args=ap.parse_args()
    files=sorted(HERE.glob('witness-1*-*-archive-*.json'))
    exact_short,=read(G/'maximum-18.json.gz')
    results=[]
    for f in files:
        if args.family and f'-{args.family}-' not in f.name:continue
        seed=read(f);p=seed['vertices']
        near={v for v in p if v<256};far=set(p)-near
        short=exact_short if args.max_short else seed['short']
        near=(near-set(seed['short']))|set(short)
        ports={v+256 for q in (short,seed['long']) for v in (q[0],q[-1])}
        known=(187 if args.max_short and len(seed['short'])!=len(short) else len(p)-1)
        paths,meta=solve(near,ports,far,args.omissions,known+1)
        found=[]
        for q in paths:
            h=sha256(','.join(map(str,q)).encode()).hexdigest()[:12]
            name=f'repair-{len(q)-1}-{h}.json'
            (HERE/name).write_text(json.dumps(dict(vertices=q,edges=len(q)-1,seed=f.name,
                actual_short=short,actual_long=seed['long'],removed_far=sorted(far-set(q)),
                added_far=sorted({v for v in q if v>=256}-far),pairs=checked(q,9)),separators=(',',':'))+'\n')
            found.append(name)
        results.append(dict(seed=f.name,known=known,threshold=known+1,omissions=args.omissions,
                            scope='exact native and both returns nonterminal',**meta,witnesses=found))
    label=f'{args.family}-{args.omissions}'+('-maxshort' if args.max_short else '')
    (HERE/f'repairs-{label}.json').write_text(json.dumps(results,indent=1)+'\n')
    print(len(results),sum(r['trials'] for r in results),sum(r['candidate_subsets'] for r in results),[(r['seed'],r['witnesses']) for r in results if r['witnesses']][:5])


if __name__=='__main__':main()
