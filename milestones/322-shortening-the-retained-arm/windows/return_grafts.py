"""Attach recorded eight-cube intervals to a prescribed genuine-return construction."""
from argparse import ArgumentParser
from heapq import heappush,heappushpop
from time import monotonic
import sys
from windows import HERE,M,check,interval,read,save
from return_search import geometry
sys.path.insert(0,str(HERE.parent/'audit'))
from two_facet_core import Rebuild


def word(p):
    key={}
    return tuple(key.setdefault(v^w,len(key)) for v,w in zip(p,p[1:]))


def library():
    rows=read(M/'248-rooted-arm-capacity/parents.json')['rows']
    source=[r['path'] for r in rows]
    for group in read(M/'248-rooted-arm-capacity/attainers.json')['records']:
        source.extend(r['path'] for r in group['paths'])
    words={word(p[i:]) for line in source for p in (line,line[::-1]) for i in (0,1,2,4,8,12)}
    tree={}
    for w in sorted(words):
        branch=tree
        for bit in w:
            branch=branch.setdefault(bit,{})
    return tree,len(words)


def short_routes(run,trip,limit):
    a,b=run[-1],trip[0]
    c=trip[-1]
    # The prescribed far site above the other end of the returning component
    # may neither coincide with nor touch the bridge in the opposite facet.
    sites={v for v in range(256) if v not in set(run+trip)-{a,b} and (v^c).bit_count()>1}
    if a not in sites or b not in sites:
        return []
    paths=[[a]]
    finished=[]
    dist={b:0}
    queue=[b]
    for v in queue:
        for u in interval.N[v][:8]:
            if u in sites and u not in dist:
                dist[u]=dist[v]+1
                queue.append(u)
    if a not in dist:
        return []
    for k in range(dist[a]+3):
        nxt=[]
        for p in paths:
            for w in interval.N[p[-1]][:8]:
                if w not in dist or w in p or k+1+dist[w]>dist[a]+2:
                    continue
                if any((u^w).bit_count()==1 for u in p[:-1]):
                    continue
                if w==b:
                    finished.append(p+[w])
                    if len(finished)>=limit:
                        return finished
                else:
                    nxt.append(p+[w])
        paths=nxt
    return finished


def graft(base,trie,rank,minimum,stop):
    if base[-1]<256:
        v=base[-1]+256
        if v in base or any((v^w).bit_count()==1 for w in base[:-1]):
            return 0
        base=base+[v]
    tip=base[-1]-256
    legal={u for u in range(256) if u+256 not in base and all(
           ((u+256)^v).bit_count()!=1 for v in base[:-1])}
    count=0
    path=[tip]
    seen=set()
    def extend(tree,axes,used):
        nonlocal count
        count+=1
        if count%2048==0 and monotonic()>=stop:
            raise TimeoutError
        # The catalogue path itself is induced. Only contacts with the fixed
        # base have to be checked after the labels have been embedded.
        if len(path)>=minimum:
            length=len(base)+len(path)-2
            if len(rank)<12 or length>=rank[0][0]:
                line=tuple(base)+tuple(v+256 for v in path[1:])
                if line not in seen:
                    if len(rank)<12:
                        heappush(rank,(length,line))
                    else:
                        heappushpop(rank,(length,line))
                    seen.add(line)
        v=path[-1]
        for label,branch in tree.items():
            physical=(axes[label],) if label<len(axes) else (a for a in range(8) if not used&(1<<a))
            for a in physical:
                w=v^(1<<a)
                if w not in legal:
                    continue
                path.append(w)
                if label<len(axes):
                    extend(branch,axes,used)
                else:
                    assert label==len(axes)
                    extend(branch,axes+(a,),used|(1<<a))
                path.pop()
    extend(trie,(),0)
    return count


def main():
    ap=ArgumentParser()
    ap.add_argument('--seconds',type=int,default=18)
    ap.add_argument('--routes',type=int,default=4)
    ap.add_argument('--nodes',type=int,default=16000)
    ap.add_argument('--minimum',type=int,default=12)
    args=ap.parse_args()
    core,triple,runs=geometry()
    prior=read(HERE.parent/'audit/returns.json')['30']['1']['witness']
    check(prior)
    greedy=[]
    for shift in range(9):
        for direction in (-1,1):
            order=[1<<((shift+direction*i)%9) for i in range(9)]
            for line in (prior,prior[::-1]):
                p=list(line)
                present=set(p)
                touches=[sum(w in present for w in interval.N[v]) for v in range(512)]
                for side in (0,1):
                    p.reverse()
                    while True:
                        choices=[p[-1]^step for step in order if p[-1]^step not in present
                                 and touches[p[-1]^step]==1]
                        if not choices:
                            break
                        v=choices[0]
                        p.append(v)
                        present.add(v)
                        for w in interval.N[v]:
                            touches[w]+=1
                greedy.append(p)
    baseline=max(greedy,key=len)
    check(baseline)
    dest=HERE/'return-construction.json'
    if not dest.exists() or len(baseline)-1>read(dest)['edges']:
        save(dest,dict(edges=len(baseline)-1,path=baseline,starting_edges=len(prior)-1,
                       scope='Direct induced endpoint extensions of the audited returning path.'))
    trie,words=library()
    # Vary which two native tips are joined by the bridge. The far site
    # directly beyond the returning native run is part of every base.
    bases=[]
    for r in runs:
        for p in (r,r[::-1]):
            for t in (triple[::-1],triple):
                for bridge in short_routes(p,t,args.routes):
                    base=p+[v+256 for v in bridge]+t+[t[-1]+256]
                    check(base)
                    bases.append(base)
    bases.sort(key=lambda p:(len(p),p))
    reserve=monotonic()+args.seconds
    ranks=[]
    completed=0
    per=max(.08,args.seconds*.52/max(1,2*len(bases)))
    for base in bases:
        group=[]
        for orientation in (base,base[::-1]):
            try:
                graft(orientation,trie,group,args.minimum,min(reserve,monotonic()+per))
                completed+=1
            except TimeoutError:
                pass
        ranks.extend(group)
        if monotonic()>=reserve:
            break
    ranks=sorted(set(ranks+[(len(baseline)-1,tuple(baseline))]),reverse=True)
    assert ranks
    best,seq=ranks[0]
    check(seq)
    before=best
    seeds_examined=0
    for _,seed in ranks:
        if monotonic()>=reserve:
            break
        search=Rebuild(best,args.nodes,deadline=min(reserve,monotonic()+.3))
        try:
            search.run(list(seed))
        except (StopIteration,TimeoutError):
            pass
        seeds_examined+=1
        if search.best>best:
            best,seq=search.best,search.witness
            check(seq)
            if best>=192:
                save(HERE.parent/'longer-snake.json',dict(edges=best,vertices=seq))
                break
    assert len(seq)==best+1
    assert any(list(seq[i:i+len(core)]) in (core,core[::-1]) for i in range(len(seq)-len(core)+1))
    through=[triple[0]+256]+triple+[triple[-1]+256]
    assert any(list(seq[i:i+5]) in (through,through[::-1]) for i in range(len(seq)-4))
    result=dict(edges=best,path=seq,embedded_arm_seed_edges=before,seed_templates=words,
                bridge_bases=len(bases),completed_embeddings=completed,retained_seeds=len(ranks),
                expanded_seeds=seeds_examined,seconds=args.seconds,search_node_limit_per_seed=args.nodes,
                scope='A construction, with finite bridge and donor samples and bounded extensions.')
    if not dest.exists() or read(dest)['edges']<best:
        save(dest,result)
    print('Genuine return with 92-edge retained arm:',best,'edges; embedded seed',before,flush=True)


if __name__=='__main__':
    main()
