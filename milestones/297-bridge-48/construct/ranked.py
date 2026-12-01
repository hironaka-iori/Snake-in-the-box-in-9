"""Rank complete right arms by their compatible left arms, then optimise the left end."""
import argparse
from collections import defaultdict
import json
import random

from construct import (HERE,LAST,PREV,BIT,NB,HOOD,blocked,check_path,flood,
                       masks,native,read,seeds,sources,winners)


def partner_masks(lefts,groups):
    occupied=[0]*512
    for i,p in enumerate(lefts):
        flag=1<<i
        for v in p[1:]:occupied[v]|=flag
    contacts=[]
    for v in range(512):
        contact=occupied[v]
        for d in range(9):contact|=occupied[v^(1<<d)]
        contacts.append(contact)
    lookup={}
    for label,rows in groups.items():
        words={l for l,r in rows}
        left_bits=dict.fromkeys(words,0)
        sizes={len(w) for w in words}
        for i,p in enumerate(lefts):
            for k in sizes:
                if k<len(p) and p[1:1+k] in left_bits:left_bits[p[1:1+k]]|=1<<i
        bad=defaultdict(int)
        for l,r in rows:bad[r]|=left_bits[l]
        lookup[label]=(bad,{len(r) for r in bad})
    return contacts,lookup


def ranked_cases(core,banks,groups,known,args):
    lefts=sorted(banks[0],key=lambda p:(-len(p),p))
    contacts,lookup=partner_masks(lefts,groups)
    available=(1<<len(lefts))-1
    before=blocked(core[1:])
    right_only={r for l,r in groups["escaped192"] if not l}
    unilateral={k:{w for w in right_only if len(w)==k} for k in {len(w) for w in right_only}}
    raw=[]
    for p in sorted(banks[1]):
        n=len(p)-1
        if n<18 or any(p[1:k+1] in words for k,words in unilateral.items() if n>=k):continue
        opts=available
        for v in p[1:]:opts&=~contacts[v]
        fit={}
        for label in ("all","escaped191","escaped192"):
            if label!="all":
                bad,ks=lookup[label]
                for k in ks:
                    if k<=n:opts&=~bad.get(p[1:1+k],0)
            if opts:fit[label]=lefts[(opts&-opts).bit_length()-1]
        if "escaped192" not in fit:continue
        earliest=max((k for k in range(1,9) if p[1:k+1] in known[k]),default=0)
        cap=80+n+flood(core[0],before|blocked(p[1:]))
        band=sum(n>=t for t in (35,55,70,81))
        match_band=0 if earliest<=3 else 1 if earliest<8 else 2
        quality=(cap>=192,n+len(fit["escaped192"]),min(cap,200),len(fit["escaped192"]),p)
        raw.append((quality,(band,match_band),p,fit,cap,earliest))
    raw.sort(reverse=True)
    selected={}
    def add(entry):
        p=entry[2]
        if p not in selected:selected[p]=entry
    # Reserve the first third for the strongest demonstrated paired lengths.
    for entry in raw[:args.rights//3]:add(entry)
    cells=defaultdict(list)
    for entry in raw:cells[entry[1]].append(entry)
    for level in range(len(raw)):
        for cell in sorted(cells):
            if level<len(cells[cell]):add(cells[cell][level])
            if len(selected)>=args.rights:break
        if len(selected)>=args.rights:break
    return list(selected.values()),len(raw)


def optimise_left(core,r,fit,groups,budget,rng):
    blocked_at=defaultdict(dict)
    for label,rules in groups.items():
        for a,b in rules:
            if r[1:1+len(b)]==b:
                blocked_at[label].setdefault(len(a),set()).add(a)
    assert all(0 not in d for d in blocked_at.values())
    best={label:p for label,p in fit.items()}
    path=[core[0]]
    visited=0
    pruned=0
    cutoff=False
    def visit(v,closed,live191,live192):
        nonlocal visited,pruned,cutoff
        if visited>=budget:
            cutoff=True
            return
        visited+=1
        d=len(path)-1
        if live191 and d in blocked_at["escaped191"]:
            live191=tuple(path[1:]) not in blocked_at["escaped191"][d]
        live192=live192 and live191
        if live192 and d in blocked_at["escaped192"]:
            live192=tuple(path[1:]) not in blocked_at["escaped192"][d]
        labels=["all"]
        if live191:labels.append("escaped191")
        if live192:labels.append("escaped192")
        for label in labels:
            if len(path)>len(best[label]):best[label]=tuple(path)
        # The continuation lies in the reachable component and alternates colours.
        if d%5==0 and d+flood(v,closed)<=min(len(best[label])-1 for label in labels):
            pruned+=1
            return
        opts=NB[v]&~closed
        closed|=HOOD[v]
        moves=[]
        while opts:
            b=opts&-opts
            opts-=b
            w=b.bit_length()-1
            moves.append((rng.random()*5+(NB[w]&~closed).bit_count(),w))
        for _,w in sorted(moves,reverse=True):
            path.append(w)
            visit(w,closed,live191,live192)
            path.pop()
            if cutoff:return
    visit(path[0],blocked(core[1:])|blocked(r[1:]),True,True)
    for label,p in best.items():
        check_path(list(p[:0:-1])+core+list(r[1:]))
        if label!="all":
            assert not any(p[1:1+len(a)]==a and r[1:1+len(b)]==b for a,b in groups[label])
    return best,visited,pruned,not cutoff


def main(args):
    core,initial=seeds()
    archive=sources()
    raw=masks()[48]
    first={(a[::-1],b) for s,rows in raw.items() if s!="patterns192" for a,b in rows}
    second=first|{(a[::-1],b) for a,b in raw["patterns192"]}
    groups={"escaped191":first,"escaped192":second}
    prior=read(PREV/"prefix8.json")
    known={k:{tuple(e["tail"][:k]) for row in prior.values() for e in row["examples"]
              if e["bridge"]==48 and e["side"]=="right"} for k in range(1,9)}
    banks,stats=native(core,initial,archive,args,second)
    before=winners(core,banks,groups,raw,archive)
    cases,total=ranked_cases(core,banks,groups,known,args)
    rows=[]
    rng=random.Random(args.seed+297)
    for _,_,r,fit,cap,agreement in cases:
        best,n,pruned,complete=optimise_left(core,r,fit,groups,args.free_nodes,rng)
        for p in best.values():
            banks[0].setdefault(p,dict(kind="unrestricted",fixed_right=list(r)))
        rows.append(dict(right=list(r),source=banks[1][r],right_edges=len(r)-1,
                         inherited_agreement=agreement,initial_bound=cap,visited=n,
                         capacity_prunings=pruned,exhaustive=complete,
                         initial_edges={k:len(p)+len(r)+78 for k,p in fit.items()},
                         left={k:list(p) for k,p in best.items()},
                         edges={k:len(p)+len(r)+78 for k,p in best.items()}))
        if len(rows)%25==0:print("Right arms",len(rows),flush=True)
        if len(best["all"])+len(r)+78>=192:break
    final=winners(core,banks,groups,raw,archive)
    rebuilt={}
    for side in range(2):
        alternatives=[*banks]
        alternatives[side]={p:d for p,d in banks[side].items() if d["kind"]!="seed"}
        if not alternatives[side]:continue
        for label,w in winners(core,alternatives,groups,raw,archive).items():
            if label not in rebuilt or w["edges"]>rebuilt[label]["edges"]:
                rebuilt[label]=w
    output=dict(settings=vars(args),bridge=48,archives={"190":1042,"191":131},native=stats,
                eligible_rights=total,bank_sizes=list(map(len,banks)),before_unrestricted=before,best=final,
                best_with_rebuilt_arm=rebuilt,
                right_arm_convention="Each listed right arm ends at its final vertex. Its left arm is unrestricted.",
                right_cases=rows)
    dest=HERE/args.output
    temp=dest.with_suffix(".tmp")
    temp.write_text(json.dumps(output,separators=(",",":"))+"\n",encoding="utf8")
    temp.replace(dest)
    print({k:v["edges"] for k,v in final.items()},"exhausted",sum(x["exhaustive"] for x in rows),len(rows))


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--queries",type=int,default=5500)
    parser.add_argument("--occurrences",type=int,default=160)
    parser.add_argument("--maps",type=int,default=10)
    parser.add_argument("--pool",type=int,default=850)
    parser.add_argument("--trims",type=int,default=7)
    parser.add_argument("--rights",type=int,default=140)
    parser.add_argument("--free-nodes",type=int,default=20000)
    parser.add_argument("--seed",type=int,default=1297)
    parser.add_argument("--output",default="ranked-right.json")
    main(parser.parse_args())
