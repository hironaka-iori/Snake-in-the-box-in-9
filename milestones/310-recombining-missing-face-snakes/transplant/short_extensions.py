"""Add the unique exterior tip when a 26-edge path has a tight span of 25."""
from collections import Counter
from itertools import permutations
from math import factorial,perm
from batch import HERE
from scan import load,save
from scaffolds import shape,induced

def main():
    d=load(HERE/"short-scaffolds.json");F=set(d["face"]);d25=d["lengths"]["25"];d26=d["lengths"]["26"]
    inner=[]
    for pi in permutations(range(5)):
        mp=[sum(1<<b for j,b in enumerate(pi) if x>>j&1) for x in range(32)]
        for delta in range(32):
            if {mp[v]^delta for v in F}==F:inner.append([u^delta for u in mp])
    assert len(inner)==4
    bounds=Counter();extra=Counter();minimal={};representatives={}
    for item in d25["representatives"]:
        q=item["vertices"];k=item["exterior_coordinates"];orbits=set()
        for mp in inner:
            for p in permutations(range(k)):
                word=tuple(mp[v&31]|sum(1<<(5+b) for j,b in enumerate(p) if (v>>(5+j))&1) for v in q)
                orbits.add(word);orbits.add(word[::-1])
        assert len(orbits)%factorial(k)==0;factor=len(orbits)//factorial(k)
        bounds[k]+=factor
        for side in (0,1):
            for a in range(k+1):
                v=q[0 if side==0 else -1]^(1<<(5+a));path=([v]+q if side==0 else q+[v])
                used=k+int(a==k)
                if induced(path,5+used):
                    extra[used]+=factor;sig=shape(path,True);minimal[sig]=used
                    representatives.setdefault(sig,dict(exterior_coordinates=used,vertices=path))
    assert dict(bounds)=={int(k):v for k,v in d25["orientation_and_exterior_renaming_classes"].items()}
    tight={int(k):v for k,v in d26["orientation_and_exterior_renaming_classes"].items()}
    assert not set(minimal).intersection(shape(r["vertices"],True) for r in d26["representatives"])
    all_co=Counter(tight)+extra
    all_classes={n:int(d26["marked_isometry_classes_by_dimension"][str(n)])+sum(v<=n-5 for v in minimal.values()) for n in range(6,10)}
    labelled={n:sum(v*perm(n-5,k) for k,v in all_co.items() if k<=n-5) for n in range(6,10)}
    save(HERE/"all-26.json",dict(tight_span_25_coefficients=extra,tight_span_26_coefficients=tight,
        all_labelled_oriented_coefficients=all_co,all_marked_classes_by_dimension=all_classes,
        all_labelled_oriented_by_dimension=labelled,extra_representatives=list(representatives.values())))
    print(extra,all_co,all_classes,labelled,flush=True)
if __name__=="__main__":main()
