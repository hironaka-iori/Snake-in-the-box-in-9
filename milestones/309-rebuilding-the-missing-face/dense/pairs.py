"""Count the two-outside-vertex class, grouped by contacts along the template paths."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import json
from math import comb
from census import HERE, PREV, main as one_outside, count_subsets, paths

N=9
LIMIT=11


@lru_cache(None)
def reflected(length, mask):
    return sum((mask>>i&1)<<(length-1-i) for i in range(length))


@lru_cache(None)
def choices(m,red,blue):
    options={}
    for rem in range(1<<m):
        kept=((1<<m)-1)^rem
        a=red&kept; b=blue&kept
        h=a.bit_count(); k=b.bit_count()
        if h>2 or k>2 or (kept<<1 & kept>>1 & (a|b)) or ((kept<<1|kept>>1) & a & b):
            continue
        runs=joins=0; bits=kept
        while bits:
            start=bits&-bits
            # Extract the bottommost consecutive run of one-bits.
            run=(bits^(bits+start))&bits
            rr=a&run; bb=b&run
            if rr.bit_count()>1 or bb.bit_count()>1:
                break
            runs+=1; joins+=bool(rr and bb); bits^=run
        else:
            if joins>1:
                continue
            key=(rem.bit_count(),runs-1,h,k,joins)
            if key in options:options[key][0]+=1
            else:options[key]=[1,rem]
    return options


def pair_types(parts,selected):
    contacts={}
    for z in set(range(512))-selected:
        c={}
        for i,part in enumerate(parts):
            mask=sum(1<<j for j,v in enumerate(part) if (v^z).bit_count()==1)
            if mask:c[i]=mask
        contacts[z]=c
    groups={}
    for y,z in combinations(sorted(contacts),2):
        adj=int((y^z).bit_count()==1)
        a,b=contacts[y],contacts[z]
        items=[(i,a.get(i,0),b.get(i,0)) for i in sorted(a.keys()|b.keys())]
        if sum((u|v).bit_count() for i,u,v in items)-4+2*adj>LIMIT:continue
        directions=[]
        for swap in (False,True):
            word=[]
            for i,u,v in items:
                if swap:u,v=v,u
                m=len(parts[i])
                word.append((m, min((u,v),(reflected(m,u),reflected(m,v)))))
            directions.append(tuple(sorted(word)))
        key=adj,min(directions)
        if key in groups:groups[key][0]+=1
        else:groups[key]=[1,(y,z,adj,items)]
    return groups


@lru_cache(None)
def ordinary(types,allowance):
    # Temporary vertex labels allow samples to be mapped to any list of
    # untouched components of these same sizes in this order.
    offset=0; fake=[]
    for m in types:
        fake.append(list(range(offset,offset+m)));offset+=m
    return count_subsets(fake,[0]*len(fake),allowance)


def completions(parts,adj,items):
    items=sorted(items,key=lambda x:-(x[1]|x[2]).bit_count())
    touched={i for i,_,_ in items}
    untouched=sorted((part for i,part in enumerate(parts) if i not in touched),key=len)
    types=tuple(map(len,untouched))
    labels=[v for part in untouched for v in part]
    future=sum((r|b).bit_count() for _,r,b in items)
    states={(0,0,0,0,0):[1,()]}
    for i,r,b in items:
        future-=(r|b).bit_count()
        opt=choices(len(parts[i]),r,b)
        updated={}
        for (d,c,h,k,l),(count,example) in states.items():
            for (dd,cc,hh,kk,ll),(ways,removed) in opt.items():
                a,bh=h+hh,k+kk
                if a+adj>2 or bh+adj>2 or l+ll+adj>1:continue
                if d+dd+max(0,future-(4-2*adj-a-bh))>LIMIT:continue
                key=(d+dd,c+cc,a,bh,l+ll)
                if key in updated:updated[key][0]+=ways*count
                else:updated[key]=[ways*count,example+tuple(v for j,v in enumerate(parts[i]) if removed>>j&1)]
        states=updated
        if not states:return
    for (d,c,h,k,_),(count,example) in states.items():
        for (dd,cc,_),(ways,rem) in ordinary(types,LIMIT-d).items():
            yield d+dd-2,len(parts)+c+cc+2-h-k-adj,count*ways,example+tuple(labels[j] for j in rem)


def main():
    basefile=HERE/"q9-one-outside.json"
    base=json.loads(basefile.read_bytes()) if basefile.exists() else one_outside(9,True)
    spectra=[Counter() for _ in range(10)]
    maxima={s["components"]:s for s in base["exact_edge_maxima"]}
    profiles=[]
    cubes=json.loads((PREV/"theory/direct_faces.json").read_bytes())["orbits_of_16"]
    for row in cubes:
        rep=row["mask"];rank=sum(v>0 for v in row["axis_edge_counts"])
        nmask=row["orbit"]*comb(9,rank)//comb(5,rank)
        sel={v for v in range(512) if (rep>>(v&31)&1)^((v>>5).bit_count()&1)}
        parts=paths(sel,9)
        groups=pair_types(parts,sel)
        used=0; original_count=sum(s[0] for s in groups.values())
        for multiple,(y,z,adj,items) in groups.values():
            contributes=False
            for d,k,ways,removed in completions(parts,adj,items):
                assert 8<=d<=9
                contributes=True;spectra[d][k]+=ways*multiple*nmask
                if k in maxima and maxima[k]["deficit"]<=d:continue
                witness=(sel-set(removed))|{y,z}
                assert len(witness)==256-d and len(paths(witness,9))==k
                maxima[k]=dict(components=k,edges=256-d-k,deficit=d,five_cube_mask=rep,
                               added_vertices=[y,z],deleted_vertices=sorted(removed))
            if contributes:used+=1
        profiles.append(dict(mask=rep,templates=nmask,screened_labelled_pairs=original_count,
                             contact_types=len(groups),contributing_types=used))
        print(rep,len(groups),used,flush=True)
    for d,row in enumerate(base["rows"]):
        counts=Counter({int(k):v for k,v in row["by_components"].items()}); counts.update(spectra[d])
        row.update(by_components=dict(sorted(counts.items())),two_outside_by_components=dict(sorted(spectra[d].items())),
                   two_outside=sum(spectra[d].values()),total=sum(counts.values()))
    base.update(permitted_outsiders=2,pair_classes=profiles,exact_edge_maxima=[maxima[k] for k in sorted(maxima)])
    (HERE/"q9-complete.json").write_text(json.dumps(base,indent=2)+"\n",encoding="ascii")
    print("Complete maxima",len(maxima),"two-outsider counts",[sum(r.values()) for r in spectra],flush=True)


if __name__=="__main__":
    main()
