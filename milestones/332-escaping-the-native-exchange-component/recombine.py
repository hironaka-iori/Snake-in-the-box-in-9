"""Join native runs with opposite intervals drawn independently from the aligned archive."""
from argparse import ArgumentParser
from itertools import permutations, product
from pathlib import Path
from time import monotonic
import gzip
import json

from bridges import ALL, HERE, NEAR, PREVIOUS, checked


def read(p):
    return json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())


def intervals(ports):
    # Every induced opposite component is an unoriented path, possibly one vertex.
    parts=set()
    for row in read(HERE/'archive/far-alignments.json.gz'):
        sites=int(row['far_hex'],16)
        while sites:
            v=(sites & -sites).bit_length()-1
            p=[v]
            for side in range(2):
                while True:
                    choices=sites & NEAR[p[-1]]
                    if len(p)>1:
                        choices &= ~(1<<p[-2])
                    if not choices:
                        break
                    p.append((choices & -choices).bit_length()-1)
                if side==0:
                    p.reverse()
            for w in p:
                sites &= ~(1<<w)
            parts.add(min(tuple(p),tuple(reversed(p))))
    starts={v:set() for v in ports}
    for p in parts:
        for j,v in enumerate(p):
            if v in starts:
                starts[v].add(p[j:])
                starts[v].add(p[:j+1][::-1])
    return starts,len(parts)


def candidate_lists(native, starts, splice):
    tips={v for p in native for v in (p[0],p[-1])}
    sites=set().union(*native)
    table={}
    for a in tips:
        for segment in starts[a]:
            support=1<<a
            forbidden=support|NEAR[a]
            for j,b in enumerate(segment):
                if j:
                    support |= 1<<b
                    forbidden |= (1<<b)|NEAR[b]
                if j and b in sites:
                    if b in tips:
                        table.setdefault((a,b),{})[support]=(j+1,support,forbidden,segment[:j+1])
                    break
                table.setdefault((a,None),{})[support]=(j+1,support,forbidden,segment[:j+1])
    if splice:
        # Join two terminal archive intervals by one cube edge. The contact
        # across the pieces must consist exactly of that one edge.
        tips_at={}
        for a in tips:
            for size,support,blocked,path in table.get((a,None),{}).values():
                tips_at.setdefault(path[-1],[]).append((a,size,support,blocked,path))
        for x,left in tips_at.items():
            for d in range(8):
                y=x^(1<<d)
                if y<=x or y not in tips_at: continue
                for a,size,support,blocked,path in left:
                    for b,n,t,h,q in tips_at[y]:
                        if (a==b or support&t or blocked&t != 1<<y or h&support != 1<<x):
                            continue
                        total,sites,avoid=size+n,support|t,blocked|h
                        joined=path+q[::-1]
                        table.setdefault((a,b),{})[sites]=(total,sites,avoid,joined)
                        table.setdefault((b,a),{})[sites]=(total,sites,avoid,joined[::-1])
    return {k:sorted(d.values(),reverse=True) for k,d in table.items()}


def optimise(native,bank,lower,budget):
    base=sum(map(len,native))-1
    best=lower
    witness=None
    visits=0
    for order in permutations(range(4)):
        if order[0]>order[-1]:
            continue
        for rev in product((0,1),repeat=4):
            pieces=[native[i][::-1] if bit else native[i] for i,bit in zip(order,rev)]
            keys=[(pieces[t][-1],pieces[t+1][0]) for t in range(3)]
            if any(key not in bank for key in keys):
                continue
            lists=[bank[key] for key in keys]
            for p,side,index in ((pieces[0],0,order[0]),(pieces[-1],-1,order[-1])):
                options=bank.get((p[side],None),[])
                lists.append(options+([(0,0,0,())] if index<2 else []))
            if not all(lists):
                continue
            jobs=sorted(range(5),key=lambda j:len(lists[j]))
            future=[0]*6
            for j in reversed(range(5)):
                future[j]=future[j+1]+lists[jobs[j]][0][0]
            paths=[()]*5

            def choose(j,used,length):
                nonlocal best,witness,visits
                visits+=1
                if length+future[j]<=best or visits>budget:
                    return
                if j==5:
                    p=[v+256 for v in paths[3][::-1]]
                    for t,part in enumerate(pieces):
                        p.extend(part)
                        if t<3:
                            p.extend(v+256 for v in paths[t])
                    p.extend(v+256 for v in paths[4])
                    assert len(p)-1==length and checked(p)
                    best,witness=length,p
                    return
                job=jobs[j]
                for size,support,blocked,part in lists[job]:
                    if length+size+future[j+1]<=best or visits>budget:
                        break
                    if not support & used:
                        paths[job]=part
                        choose(j+1,used|blocked,length+size)
            choose(0,0,base)
            if visits>budget:
                return best,witness,visits,False
    return best,witness,visits,True


def grow(native,bank,lower,budget):
    """Select three archive connectors, then enumerate arbitrary opposite tails."""
    best,found,nodes=lower,None,0
    fixed=sum(1<<v for p in native for v in p)
    for order in permutations(range(4)):
        if order[0]>order[-1]: continue
        for rev in product((0,1),repeat=4):
            pieces=[native[i][::-1] if bit else native[i] for i,bit in zip(order,rev)]
            lists=[bank.get((p[-1],q[0]),[]) for p,q in zip(pieces,pieces[1:])]
            if not all(lists): continue
            x,y=pieces[0][0],pieces[-1][-1]
            for ca,cb,cc in product(*lists):
                if ca[2] & (cb[1]|cc[1]) or cb[2]&cc[1]: continue
                core=[]
                for j,p in enumerate(pieces):
                    core.extend(p)
                    if j<3: core.extend(w+256 for w in (ca,cb,cc)[j][3])
                # The two outer native tips have no far mirrors in any internal bridge.
                blocked=ca[2]|cb[2]|cc[2]
                avail=ALL & ~(blocked | fixed)
                lpath=[]
                rpath=[]
                def right(v,free):
                    nonlocal best,found,nodes
                    nodes+=1
                    if nodes>budget: return
                    size=len(core)+len(lpath)+len(rpath)-1
                    if size>best:
                        best=size
                        found=lpath[::-1]+core+rpath
                        assert checked(found)
                    if v is None: return
                    choices=NEAR[v]&free
                    while choices and nodes<=budget:
                        bit=choices&-choices;choices^=bit;w=bit.bit_length()-1
                        rpath.append(256+w)
                        right(w,free&~NEAR[v])
                        rpath.pop()

                def left(v,free,occupied):
                    nonlocal nodes
                    nodes+=1
                    if nodes>budget: return
                    if order[-1]<2: right(None,0)
                    if not (blocked|occupied)&(1<<y):
                        rpath.append(256+y)
                        right(y,avail&~occupied)
                        rpath.pop()
                    if v is None: return
                    choices=NEAR[v]&free
                    while choices and nodes<=budget:
                        bit=choices&-choices;choices^=bit;w=bit.bit_length()-1
                        lpath.append(256+w)
                        left(w,free&~NEAR[v],occupied|bit|NEAR[w])
                        lpath.pop()
                if order[0]<2: left(None,0,0)
                if not blocked&(1<<x):
                    lpath.append(256+x)
                    left(x,avail,(1<<x)|NEAR[x])
                    lpath.pop()
                if nodes>budget: return best,found,nodes,False
    return best,found,nodes,True


def main():
    ap=ArgumentParser()
    ap.add_argument('--extra',choices=['42','none','both','193'],default='42')
    ap.add_argument('--seconds',type=int,default=85)
    ap.add_argument('--minimum',type=int,default=186)
    ap.add_argument('--budget',type=int,default=150000)
    ap.add_argument('--outside',action='store_true')
    ap.add_argument('--splice',action='store_true')
    ap.add_argument('--global-best',action='store_true')
    ap.add_argument('--grow-tails',action='store_true')
    args=ap.parse_args()
    a,b=read(PREVIOUS/'census.json')['fixed']
    if args.extra in ('42','both'): a=[42]+a
    if args.extra in ('193','both'): b=[193]+b
    short,=read(PREVIOUS/'maximum-18.json.gz')
    longer=read(PREVIOUS/'maximum-59.json.gz')
    groups=read(PREVIOUS/'geometry/classification.json.gz')['exchange_components']
    ids=[i for g in groups if not args.outside or not g['old_members'] for i in g['members']]
    if 193 in b: ids=[i for i in ids if 65 not in longer[i]]
    preferred=[g['favourable_archive_representative'] for g in groups]+[392,569]
    ids=list(dict.fromkeys([i for i in preferred if i in ids]+ids))
    catalogue=[a,b,short]+[longer[i] for i in ids]
    starts,number=intervals({v for r in catalogue for v in (r[0],r[-1])})
    rows=[]
    end=monotonic()+args.seconds
    tag=args.extra+('-outside' if args.outside else '')+('-spliced' if args.splice else '')
    if args.grow_tails: tag+='-grown'
    threshold=args.minimum
    for i in ids:
        native=[a,b,short,longer[i]]
        bank=candidate_lists(native,starts,args.splice)
        method=grow if args.grow_tails else optimise
        best,p,visits,complete=method(native,bank,threshold-1,args.budget)
        row=dict(index=i,visits=visits,complete=complete,minimum=threshold)
        if p:
            name=f'recombined-{tag}-{i}-{best}.json'
            (HERE/name).write_text(json.dumps(dict(vertices=p,edges=best,index=i,extension=args.extra))+'\n',
                                   encoding='ascii',newline='\n')
            row.update(best=best,file=name)
            if args.global_best: threshold=best+1
        rows.append(row)
        if p or len(rows)%50==0:
            print(tag,i,best if p else '-',len(rows),flush=True)
        if best>=192 or monotonic()>end:
            break
    (HERE/f'recombination-{tag}.json').write_text(json.dumps(dict(
        distinct_opposite_components=number,minimum=args.minimum,node_budget=args.budget,rows=rows),
        separators=(',',':'))+'\n',encoding='ascii',newline='\n')


if __name__=='__main__':
    main()
