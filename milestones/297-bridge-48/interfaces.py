"""Identify interchangeable mutable faces from the occupied exterior alone."""
import argparse
from collections import defaultdict, Counter
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from face_rebuild import HERE, sources


def describe(p,d,axes,side):
    mutable_axes=[i for i in range(d) if i not in axes]
    mask=sum(1<<i for i in axes)
    bits=sum(1<<a for j,a in enumerate(axes) if side>>j&1)
    outside={v for v in p if v&mask!=bits}
    bad=set()
    ports=[]
    remainder=set(outside)
    while remainder:
        comp=[remainder.pop()]
        contacts=[]
        for v in comp:
            ns={v^(1<<j) for j in range(d)}&outside
            assert len(ns)<=2
            new=ns&remainder
            remainder-=new
            comp.extend(new)
            if ((v&mask)^bits).bit_count()==1:
                site=sum(((v>>a)&1)<<j for j,a in enumerate(mutable_axes))
                if len(ns)==2:bad.add(site)
                else:contacts.append(site)
        assert len(contacts)<=2
        ports.append(contacts)
    # A forbidden attachment can never be used, irrespective of the exterior component.
    return bad,[tuple(u for u in ls if u not in bad) for ls in ports],len(outside)


def canonical(bad,ports,d):
    count=Counter(u for ls in ports for u in ls)
    pts=sorted(bad|set(count))
    if not pts:return (0,tuple(sorted(ports))),0,tuple(range(d))
    # An invariant weighted distance histogram reduces the number of isometries to compare.
    weight={u:1+9*int(u in bad)+count[u] for u in pts}
    best_anchor=None
    anchors=[]
    for v in pts:
        signature=[0]*(d+1)
        for u in pts:signature[(v^u).bit_count()]+=weight[u]
        sig=tuple(signature)
        if best_anchor is None or sig<best_anchor:best_anchor,anchors=sig,[v]
        elif sig==best_anchor:anchors.append(v)
    best=None
    for v in anchors:
        grouped=defaultdict(list)
        for j in range(d):
            signature=[0]*(d+1)
            for u in pts:
                delta=v^u
                if delta>>j&1:signature[delta.bit_count()]+=weight[u]
            grouped[tuple(signature)].append(j)
        for order in product(*(permutations(grouped[k]) for k in sorted(grouped))):
            axes=tuple(a for group in order for a in group)
            coords={u:sum((((u^v)>>a)&1)<<j for j,a in enumerate(axes)) for u in pts}
            shape=(sum(1<<coords[u] for u in bad),
                   tuple(sorted(tuple(sorted(coords[u] for u in ls)) for ls in ports)))
            if best is None or shape<best:best,origin,perm=shape,v,axes
    return best,origin,perm


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("group",choices=["archive","controls"])
    ap.add_argument("--codim",default=2,type=int)
    args=ap.parse_args()
    classes={}
    records=[]
    cache={}
    for name,(d,p,_) in sources(args.group).items():
        for axes in combinations(range(d),args.codim):
            for side in range(1<<len(axes)):
                bad,ports,fixed=describe(p,d,axes,side)
                raw=(sum(1<<v for v in bad),tuple(sorted(tuple(sorted(x)) for x in ports)))
                if raw not in cache:cache[raw]=canonical(bad,ports,d-len(axes))
                shape,origin,perm=cache[raw]
                if shape not in classes:classes[shape]=len(classes)
                records.append([name,list(axes),side,classes[shape],fixed,origin,list(perm)])
    rows=[dict(forbidden=str(mask),ports=ports) for mask,ports in classes]
    out=HERE/f"interfaces-{args.group}-c{args.codim}.json"
    out.write_text(json.dumps(dict(classes=rows,instances=records),separators=(",",":"))+"\n",encoding="utf8")
    print(len(records),"labelled faces;",len(cache),"distinct labelled interfaces;",len(classes),"isometry classes",flush=True)


if __name__=="__main__":main()
