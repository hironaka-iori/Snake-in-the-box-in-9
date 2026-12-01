"""Move distal donor sections by cube isometries, reconnect them and pair the arms."""
import argparse
from collections import defaultdict
import heapq
from itertools import combinations
import json
import random

from witness_audit import check_path, masks
from splice_arm import BIT, HOOD, NEIGHBOURS, HERE, blocked, bridges, connect, exclusions, latest

PREV=HERE.parent/"295-short-connectors"
SHIFTS=tuple(v for v in range(512) if v.bit_count()<=2)
CLOSED_ALL=(1<<len(SHIFTS))-1
NB=[HOOD[v]^BIT[v] for v in range(512)]


def load(path):
    return json.loads(path.read_bytes())


def donors(cores):
    items=[("190-donor",48,load(PREV/"arms-mixed-best.json")["by_start"]["88"]["path"])]
    for row in map(json.loads,(PREV/"repair.jsonl").read_bytes().splitlines()):
        if row["status"]=="witness" and row["length"]==185:
            items.append(("185-"+row["id"],305,row["path"]))
    for b in cores:
        items.append(("splice-"+str(b),b,load(HERE/"splice-arm.json")["bridges"][str(b)]["best"]["path"]))
        file=HERE/"rebuild-gaps.json"
        if file.exists():
            for label,row in load(file)["bridges"][str(b)]["best"].items():
                items.append(("gap-"+str(b)+"-"+label,b,row["path"]))
    result={}
    for name,b,p in items:
        core=cores[b]
        check_path(p)
        q=p
        i=q.index(core[0])
        if q[i:i+len(core)]!=core:
            q=q[::-1]
            i=q.index(core[0])
        assert q[i:i+len(core)]==core
        for origin,arm in enumerate((q[:i+1][::-1],q[i+len(core)-1:])):
            result.setdefault(tuple(arm),(name,origin))
    return result


def placed_sections(arms,core,args,rng):
    inside=blocked(core)
    core_footprints=(blocked(core[1:]),blocked(core[:-1]))
    allowed=[sum(1<<k for k,t in enumerate(SHIFTS) if not BIT[v^t]&inside)
             for v in range(512)]
    swaps=list(combinations(range(9),2))
    rng.shuffle(swaps)
    swaps=[None]+swaps[:args.swaps]
    bins=[defaultdict(list),defaultdict(list)]
    count=[0,0]
    for swap in swaps:
        if swap is None:
            image=list(range(512))
        else:
            i,j=swap
            image=[v^((1<<i)|(1<<j)) if ((v>>i)^(v>>j))&1 else v for v in range(512)]
        for arm,(name,origin) in arms.items():
            rotated=[image[v] for v in arm]
            for trim in (0,4,9,16):
                end=len(arm)-trim
                available=CLOSED_ALL
                for start in range(end-1,2,-1):
                    available &= allowed[rotated[start]]
                    if not available:break
                    if end-start<8 or start not in (4,7,10,14,19,25,32,40):continue
                    bits=available
                    while bits:
                        bit=bits&-bits
                        bits-=bit
                        shift=SHIFTS[bit.bit_length()-1]
                        if not shift and swap is None:continue
                        p=tuple(v^shift for v in rotated[start:end])
                        if p==arm[start:end]:continue
                        for rev,q in ((False,p),(True,p[::-1])):
                            tail_block=blocked(q[1:])
                            for side,anchor in enumerate((core[0],core[-1])):
                                fixed=core_footprints[side]
                                if not NB[q[0]] & ~(tail_block|fixed):continue
                                if not NB[anchor] & ~(tail_block|fixed):continue
                                count[side]+=1
                                group=(origin,start//10,rev)
                                bank=bins[side][group]
                                rank=len(q)+min(start,24)*.25+rng.random()*8-(q[0]^anchor).bit_count()*.3
                                keep=max(10,args.placements//7)
                                if len(bank)>=keep and rank<=bank[0][0]:continue
                                entry=(rank,count[side],q,(name,origin,start,end,swap,shift,rev))
                                if len(bank)<keep:heapq.heappush(bank,entry)
                                else:heapq.heapreplace(bank,entry)
    selected=[]
    for bins_for_side in bins:
        ranked=[sorted(bank,reverse=True) for _,bank in sorted(bins_for_side.items())]
        # Balance section length against the original cut and source arm.
        found={}
        for index in range(max(map(len,ranked),default=0)):
            for entries in ranked:
                if index<len(entries):
                    rank,_,p,info=entries[index]
                    found.setdefault(p,(info,rank))
                if len(found)==args.placements:break
            if len(found)==args.placements:break
        selected.append(found)
    return selected,count


def compatibility(arms,grouped):
    ordered=sorted(arms[1],key=lambda p:(-len(p),p))
    at=[0]*512
    moved=0
    for j,p in enumerate(ordered):
        flag=1<<j
        if arms[1][p]["kind"]=="moved":moved|=flag
        for v in p[1:]:at[v]|=flag
    collisions=[]
    for v in range(512):
        forbidden=at[v]
        for w in NEIGHBOURS[v]:forbidden|=at[w]
        collisions.append(forbidden)
    shifted={}
    for label,rows in grouped.items():
        right_words={r for l,r in rows}
        by_right={word:0 for word in right_words}
        lengths=sorted({len(w) for w in right_words})
        for j,p in enumerate(ordered):
            for n in lengths:
                w=p[1:n+1]
                if len(w)==n and w in by_right:by_right[w]|=1<<j
        by_left=defaultdict(int)
        for l,r in rows:by_left[l]|=by_right[r]
        shifted[label]=(by_left,sorted({len(w) for w in by_left}))
    best={}
    for l in sorted(arms[0],key=lambda p:(-len(p),p)):
        good=(1<<len(ordered))-1
        for v in l[1:]:good&=~collisions[v]
        options=good
        for category in ("all","escaped191","escaped192"):
            if category!="all":
                by_left,lengths=shifted[category]
                for n in lengths:
                    if n<len(l):options&=~by_left.get(l[1:n+1],0)
            for name,free in ((category,options),("both_moved_"+category,
                               options&moved if arms[0][l]["kind"]=="moved" else 0)):
                if free:
                    r=ordered[(free&-free).bit_length()-1]
                    if name not in best or len(l)+len(r)>sum(map(len,best[name])):
                        best[name]=(l,r)
    return best


def run(b,core,donor_arms,mask_data,snapshot,args):
    rng=random.Random(args.seed+b)
    plans,generated=placed_sections(donor_arms,core,args,rng)
    fixed=[blocked(core[1:]),blocked(core[:-1])]
    cuts=exclusions(b,snapshot)
    banks=[{},{}]
    for p,(name,side) in donor_arms.items():
        off=fixed[side]
        for i in range(len(p)):
            if i and BIT[p[i]] & off:break
            banks[side].setdefault(p[:i+1],dict(kind="original",donor=name,side=side,vertices=i+1))
            if i:off|=HOOD[p[i-1]]
    grouped={}
    before=set()
    for source,family in mask_data.items():
        if source!="patterns192":
            before.update((l[::-1],r) for l,r in family)
    grouped["escaped191"]=before
    grouped["escaped192"]={(l[::-1],r) for l,r in mask_data.get("patterns192",set())}
    material={p:(sum(BIT[v] for v in p),blocked(p),blocked(p[1:])) for plan in plans for p in plan}
    pairs=((l,r) for l in plans[0] for r in plans[1] if not material[l][0]&material[r][1])
    paired=heapq.nlargest(args.pairs,pairs,key=lambda pair:len(pair[0])+len(pair[1])
                          +rng.random()*10+.1*(plans[0][pair[0]][1]+plans[1][pair[1]][1]))
    solo=[(p,None) for p in plans[0]]+[(None,p) for p in plans[1]]
    visited=limited=productive=0
    for job in solo+paired:
        for side,suffix in enumerate(job):
            if suffix is None:continue
            descriptor,_=plans[side][suffix]
            name,origin,start,end,swap,shift,rev=descriptor
            anchor=(core[0],core[-1])[side]
            excluded=fixed[side]|material[suffix][2]
            other=job[1-side]
            if other is not None:excluded|=material[other][1]
            excluded &= ~(BIT[anchor]|BIT[suffix[0]])
            options,n,truncated=connect(anchor,suffix,excluded,cuts[side],start+args.extra,args.nodes,rng)
            visited+=n
            limited+=truncated
            productive+=bool(options)
            options.sort(key=len,reverse=True)
            seen=set()
            for p in options:
                tag=(p[1:17],len(p))
                if tag in seen:continue
                seen.add(tag)
                for trim in range(3):
                    q=p[:len(p)-trim]
                    banks[side].setdefault(q,dict(kind="moved",donor=name,origin=origin,
                        section=[start,end],coordinates=swap,translation=shift,reverse=rev,
                        connector_edges=len(p)-len(suffix),outer_trim=trim))
                if len(seen)>=args.keep:break
    best={}
    for kind,(l,r) in compatibility(banks,grouped).items():
        path=list(l[:0:-1])+core+list(r[1:])
        check_path(path)
        counts={}
        for source,rows in mask_data.items():
            counts[source]=sum(len(a)<len(l) and len(z)<len(r) and
                tuple(reversed(a))==l[1:1+len(a)] and z==r[1:1+len(z)] for a,z in rows)
        for source,n in counts.items():
            target=192 if source=="patterns192" else 191
            assert not n or len(path)-1<target
            if kind.endswith("escaped192") or kind.endswith("escaped191") and target==191:assert not n
        best[kind]=dict(edges=len(path)-1,path=path,arm_lengths=[len(l)-1,len(r)-1],
                        contained_masks=counts,origins=[banks[0][l],banks[1][r]])
    print(b,{k:v["edges"] for k,v in best.items()},visited,flush=True)
    return dict(eligible_placements=generated,retained_placements=list(map(len,plans)),
                single_jobs=len(solo),paired_jobs=len(paired),visited=visited,truncated=limited,
                productive=productive,arms=list(map(len,banks)),best=best)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--swaps",type=int,default=12)
    parser.add_argument("--placements",type=int,default=180)
    parser.add_argument("--pairs",type=int,default=160)
    parser.add_argument("--nodes",type=int,default=360)
    parser.add_argument("--extra",type=int,default=12)
    parser.add_argument("--keep",type=int,default=8)
    parser.add_argument("--seed",type=int,default=296)
    parser.add_argument("--output",default="moved-splice.json")
    args=parser.parse_args()
    cores=bridges()
    arms=donors(cores)
    snapshot=sorted(k for k,r in latest(HERE/"prefix-191.jsonl").items() if r["status"]=="excluded")
    forbidden=masks(snapshot)
    data=dict(settings=vars(args),certified_prefixes=snapshot,bridges={})
    for b,c in sorted(cores.items()):
        data["bridges"][str(b)]=run(b,c,arms,forbidden[b],snapshot,args)
        file=HERE/args.output
        tmp=file.with_suffix(".tmp")
        tmp.write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="utf8")
        tmp.replace(file)
