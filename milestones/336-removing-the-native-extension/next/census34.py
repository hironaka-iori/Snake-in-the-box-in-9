"""Recover length-34 native returns by exchanges from subpaths of the 35-edge maxima."""
from collections import deque
from pathlib import Path
import gzip
import json
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
PRIOR=M/'331-rebuilding-the-longer-return'
sys.path.insert(0,str(M/'329-moving-a-return-port/geometry/iterations'))
from iterate import N,mask,neighbours,vertices


def read(p):
    return json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())


def save(p,rows):
    p.write_bytes(gzip.compress(json.dumps(rows,separators=(',',':')).encode(),mtime=0))


def canon(p):
    return tuple(p) if p[0]<p[-1] else tuple(reversed(p))


def rooted(root,sites):
    even=mask(v for v in vertices(sites) if v.bit_count()%2==0)
    out=[];visits=0
    def step(path,free,left):
        nonlocal visits
        visits+=1
        if not left:
            out.append(canon(path));return
        if free.bit_count()<left:return
        tip=path[-1]
        if left%3==0:
            reached=N[tip]&free;pending=reached
            while pending:
                first=pending&-pending
                pending^=first
                fresh=N[first.bit_length()-1]&free&~reached
                pending|=fresh;reached|=fresh
            free=reached
            colour=even if tip.bit_count()%2 else ~even
            if (free&colour).bit_count()<(left+1)//2 or (free&~colour).bit_count()<left//2:return
        for u in vertices(N[tip]&free):
            step(path+(u,),free&~N[tip],left-1)
    step((root,),sites^(1<<root),34)
    return out,visits


def main():
    census=read(PRIOR/'census.json')
    region=census['regions'][1]
    sites=mask(region['sites'])
    opt=read(PRIOR/'maximum-59.json.gz')
    seeds={canon(q) for p in opt for q in (p[1:],p[:-1])}
    def image(v):
        return (v&31)|((1-(v>>5&1))<<6)|((1-(v>>6&1))<<5)
    assert {image(v) for v in region['sites']}==set(region['sites'])
    counts=[]
    for root in (1,71,0,26,14,7,12):
        paths,visits=rooted(root,sites)
        counts.append(dict(root=root,paths=len(paths),visited=visits))
        seeds.update(paths)
        seeds.update(canon(tuple(map(image,p))) for p in paths)
    seen=set(seeds)
    pending=deque(sorted(seeds))
    while pending:
        path=pending.popleft()
        for _,_,q in neighbours(path,sites&~mask(path)):
            key=canon(q)
            if key not in seen:
                seen.add(key)
                pending.append(key)
    rows=sorted(seen)
    assert len(rows)==region['counts']['34']
    for p in rows:
        assert len(p)==len(set(p))==35 and set(p)<=set(region['sites'])
        assert all(((u^p[i]).bit_count()==1)==(j==i+1)
                   for j,u in enumerate(p) for i in range(j))
    save(HERE/'paths-34.json.gz',rows)
    (HERE/'census.json').write_text(json.dumps(dict(seeds=len(seeds),rooted=counts,
        recovered=len(rows),previously_counted=region['counts']['34'],
        independently_checked_pairs=len(rows)*595),indent=1)+'\n')
    print(len(rows),len(rows)*595)

if __name__=='__main__':main()
