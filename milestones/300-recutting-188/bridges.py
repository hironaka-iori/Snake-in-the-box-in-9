"""Open an exact-contact cycle and join it to the path component through unused cube vertices."""
import argparse
from collections import Counter
from time import monotonic
from descend import HERE,inputs,old

ADJ=[sum(1<<(v^(1<<i)) for i in range(9)) for v in range(512)]
ALL=(1<<512)-1


def bits(points):return sum(1<<v for v in points)


def vertices(mask):
    while mask:
        low=mask&-mask
        yield low.bit_length()-1
        mask^=low


def forbidden(q):
    mask=bits(q)
    for v in q:mask|=ADJ[v]
    return mask


def parts(sites):
    unseen=set(sites);result=[]
    while unseen:
        u=next(iter(unseen));component={u};stack=[u];unseen.remove(u)
        while stack:
            for w in vertices(ADJ[stack.pop()]&bits(unseen)):
                unseen.remove(w);component.add(w);stack.append(w)
        mask=bits(component)
        tips=sorted(v for v in component if (ADJ[v]&mask).bit_count()==1)
        assert len(tips) in (0,2) and all((ADJ[v]&mask).bit_count() in (1,2) for v in component)
        path=[tips[0] if tips else min(component)]
        while len(path)<len(component):
            opts=ADJ[path[-1]]&mask&~bits(path)
            assert opts
            path.append(next(vertices(opts)))
        result.append((bool(tips),path))
    return sorted(result,key=lambda kv:(not kv[0],-len(kv[1])))


def connectors(u,v,free,first,last,pivots,cap):
    for w in vertices(pivots):yield [w]
    def visit(ray,available,ends):
        if len(ray)>=cap:return
        tip=ray[-1]
        for z in vertices(ADJ[tip]&ends):yield ray+[z]
        if len(ray)+2<=cap:
            for z in vertices(ADJ[tip]&available):
                yield from visit(ray+[z],available&~(ADJ[tip]|(1<<z)),ends&~ADJ[tip])
    if not last:return
    for w in vertices(first):
        yield from visit([w],free,last)


def main(args):
    sites,known,_=inputs(2)
    data=old.read(HERE/"level-2-disconnected.json")
    assert data["input_hash"]==old.stamp(sites)
    by_shape={};histogram=Counter()
    for n,(a,b,code,shift) in enumerate(data["placements"]):
        axes=[code>>(3*(7-j))&7 for j in range(8)]
        p={sum(((u>>j)&1)<<k for j,k in enumerate(axes))^shift for u in sites[a]}|{256+v for v in sites[b]}
        # Identical literal unions can arise through symmetries of either facet.
        key=bytes(sorted(x&255 for x in p if x<256)),bytes(sorted(x&255 for x in p if x>=256))
        if key in by_shape:continue
        components=parts(p);assert sum(is_path for is_path,q in components)==1 and len(components)>=2
        by_shape[key]=(n,components)
        histogram[tuple(len(q) for _,q in components)]+=1
    outputs={}; counts=Counter(); started=monotonic();stop=False
    for trim,opening in ((0,1),(0,2),(1,1),(0,3),(1,2),(2,1),(0,4),(2,2),(1,3),(3,1)):
        if stop:break
        for row,components in by_shape.values():
            if len(components)!=2:continue
            path=components[0][1];circle=components[1][1]
            if len(circle)-opening<2:continue
            for original in (path,path[::-1]):
                if len(original)-trim<2:continue
                a=original[:len(original)-trim];u=a[-1]
                fa=forbidden(a);pu=ADJ[u]&~forbidden(a[:-1])
                for start in range(len(circle)):
                    b=(circle+circle)[start:start+len(circle)-opening]
                    fb=forbidden(b);free=ALL&~(fa|fb)
                    for arc in (b,b[::-1]):
                        v=arc[0];pv=ADJ[v]&~forbidden(arc[1:])
                        counts["trials"]+=1
                        for bridge in connectors(u,v,free,pu&~fb,pv&~fa,pu&pv,args.bridge):
                            q=a+bridge+arc
                            if len(q)<189:continue
                            counts["connections"]+=1;k=old.shape(q)
                            if k not in known and k not in outputs:
                                old.valid(q,9);outputs[k]=dict(placement=row,trim=trim,opening=opening,bridge=bridge,path=q)
                                if len(q)>=193:
                                    old.save(HERE/"longer-snake.json",outputs[k]);stop=True;break
                        if stop:break
                    if stop:break
                if stop:break
            if stop or monotonic()-started>=args.seconds:stop=True;break
    dest=HERE/f"bridges-{args.bridge}.json"
    old.save(dest,dict(placements=len(data["placements"]),distinct_literal=len(by_shape),
                       component_sizes=[dict(sizes=list(k),placements=v) for k,v in sorted(histogram.items())],
                       elapsed_seconds=monotonic()-started,limited_or_witness=stop,counts=dict(counts),
                       new_lengths=dict(Counter(len(r["path"])-1 for r in outputs.values())),paths=list(outputs.values())))
    print("Literal unions",len(by_shape),"trials",counts,"new",Counter(len(r["path"])-1 for r in outputs.values()),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--bridge",type=int,default=8);p.add_argument("--seconds",type=int,default=65)
    main(p.parse_args())
