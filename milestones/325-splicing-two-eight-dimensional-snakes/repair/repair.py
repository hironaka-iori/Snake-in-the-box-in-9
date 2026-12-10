"""Join prescribed components using vertices strictly outside the two parent copies."""
from argparse import ArgumentParser
from collections import Counter
from itertools import islice,permutations
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from search import checked,read,save

NEAR=[{v^(1<<i) for i in range(9)} for v in range(512)]
ALL=set(range(512))


def ordered(sites):
    remaining=set(sites);result=[]
    while remaining:
        tips=sorted(v for v in remaining if len(NEAR[v]&remaining)<=1)
        if not tips:raise ValueError('cycle in required forest')
        p=[tips[0]];remaining.remove(p[0])
        for v in p:
            nxt=NEAR[v]&remaining
            if len(nxt)>1:raise ValueError('branch in required forest')
            if nxt:
                u,=nxt;remaining.remove(u);p.append(u)
        result.append(p)
    return result


def bitset(seq):return sum(1<<v for v in seq)


def strip(seq):
    return tuple(seq),bitset(seq),bitset(set(seq).union(*(NEAR[v] for v in seq)))


def solve(host,required,budget):
    required=set(required)
    parts=ordered(required)
    identity={v:i for i,p in enumerate(parts) for v in p}
    tips={v for p in parts for v in (p[0],p[-1])}
    outside=ALL-host
    contact={v:NEAR[v]&required for v in outside}
    legal={v for v,touch in contact.items() if touch<=tips and len(touch)<=2}
    possible=required|legal
    cover=[];unseen=set(possible)
    while unseen:
        u=unseen.pop();found={u};todo=[u]
        for v in todo:
            add=NEAR[v]&unseen;unseen-=add;found|=add;todo.extend(add)
        if found&required:cover.append(sorted({identity[v] for v in found&required}))
    status=dict(required_sites=len(required),components=[len(p) for p in parts],budget=budget,
                outside_contact_counts=dict(Counter(len(contact[v]) for v in legal)),
                connected_groups_of_components=cover,states=0,maximum=None)
    if len(cover)>1:
        status['reason']='The required forest is disconnected even after adding every eligible outside site.'
        return status
    tails={v:[strip([])] for v in tips}
    links={v:{} for v in tips}
    def grow(root,path,forbidden):
        tails[root].append(strip(path))
        if len(path)>=budget:return
        tip=path[-1]
        for x in (NEAR[tip]&legal)-forbidden:
            touch=contact[x]
            if not touch:
                grow(root,path+[x],forbidden|NEAR[tip]|{tip,x})
            elif len(touch)==1:
                end,=touch
                if identity[end]!=identity[root]:
                    links[root].setdefault(end,[]).append(strip(path+[x]))
    for v in tips:
        if budget==0:continue
        for u in NEAR[v]&legal:
            other=contact[u]-{v}
            if not other:
                grow(v,[u],{u})
            else:
                t,=other
                if identity[t]!=identity[v]:
                    links[v].setdefault(t,[]).append(strip([u]))
    orientations=[[(p[0],p[-1],p)] for p in parts]
    for i,p in enumerate(parts):
        if len(p)>1:orientations[i].append((p[-1],p[0],p[::-1]))
    allmask=(1<<len(parts))-1
    best=[]
    def extend(p,unused,forbidden,extras):
        nonlocal best
        status['states']+=1
        v=p[-1]
        if unused==0:
            for tail,sites,_ in tails[v]:
                if len(tail)+extras<=budget and not sites&forbidden and len(p)+len(tail)>len(best):
                    best=p+list(tail)
            return
        if extras+unused.bit_count()>budget:return
        for i,available in enumerate(orientations):
            if not (unused>>i)&1:continue
            for start,end,part in available:
                for sequence,sites,closed in links[v].get(start,[]):
                    if extras+len(sequence)+unused.bit_count()-1>budget or sites&forbidden:continue
                    extend(p+list(sequence)+part,unused^(1<<i),forbidden|closed,extras+len(sequence))
    for i,available in enumerate(orientations):
        for start,end,part in available:
            for tail,sites,closed in tails[start]:
                if len(tail)+len(parts)-1<=budget:
                    extend(list(reversed(tail))+part,allmask^(1<<i),closed,len(tail))
    status.update(individual_bridges=sum(len(segments) for choices in links.values() for segments in choices.values()),
                  individual_tails=sum(len(q) for q in tails.values()))
    if best:
        checked(best,9)
        assert set(best)&host==required
        status.update(maximum=len(best)-1,vertices=best,outside_sites=sorted(set(best)-host),
                      checked_pairs=len(best)*(len(best)-1)//2)
    else:
        status['reason']='No ordering and orientation of all required components has compatible outside bridges within budget.'
    return status


def host_for(p,rank,shift):
    perm=next(islice(permutations(range(8)),rank,None))
    q=[shift^sum(1<<perm[i] for i in range(8) if v&(1<<i)) for v in p]
    return set(p)|{256+v for v in q}


def main():
    ap=ArgumentParser();ap.add_argument('--outside',type=int,nargs='*');args=ap.parse_args()
    p=read(HERE.parent/'self-results.json')['labels']['donor-20']
    ledger=read(HERE.parent/'outside-native.json');result={}
    for key,row in ledger.items():
        if args.outside and int(key) not in args.outside:continue
        ex=row.get('example')
        if not ex:continue
        rank,shift=ex['rank'],ex['shift'];host=host_for(p,rank,shift)
        parts=ex['occupied_components'];required=set().union(*map(set,parts))
        assert required<=host and {frozenset(q) for q in ordered(required)}==set(map(frozenset,parts))
        result[key]=dict(rank=rank,shift=shift,required=sorted(required),**solve(host,required,int(key)))
    save(HERE/'representatives.json',result)
    print([(k,r['components'],r['maximum'],r['connected_groups_of_components']) for k,r in result.items()])


if __name__=='__main__':main()
