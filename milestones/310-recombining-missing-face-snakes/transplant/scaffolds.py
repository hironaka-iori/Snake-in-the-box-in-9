"""Classify all shortest containing intervals of the prescribed saturated five-face."""
from collections import Counter
from itertools import permutations,product
from math import perm
from batch import HERE
from scan import RARE,load,save

def normal(w):
    names={};return bytes(names.setdefault(a,len(names)) for a in w)

def shape(q,marked):
    w=[(v^u).bit_length()-1 for v,u in zip(q,q[1:])]
    visits=bytes(v<32 for v in q) if marked else b""
    return min((normal(w),visits),(normal(w[::-1]),visits[::-1]))

def induced(q,n):
    occupied={v:i for i,v in enumerate(q)}
    return len(occupied)==len(q) and all(abs(occupied.get(v^(1<<a),i)-i)<=1 for i,v in enumerate(q) for a in range(n))

def join(parts,bridges,layers):
    q=list(parts[0])
    for c,b,axis in zip(parts[1:],bridges,layers):q.extend(v|(1<<(5+axis)) for v in b);q.extend(c)
    return q

def paths(u,v,base,geodesic):
    allowed=(set(range(32))-base)|{u,v}
    if geodesic:
        result=[]
        for axes in permutations(a for a in range(5) if (u^v)>>a&1):
            route=[u]
            for a in axes:route.append(route[-1]^(1<<a))
            if all(z in allowed for z in route):result.append(tuple(route))
        return result
    found=[]
    def extend(p):
        if p[-1]==v:found.append(tuple(p));return
        for a in range(5):
            z=p[-1]^(1<<a)
            if z in allowed and z not in p and all((z^w).bit_count()>1 for w in p[:-1]):extend(p+[z])
    extend([u]);return found

def main():
    old=load(RARE/"layered-cores.json")
    components=old["components"];F={v for c in components for v in c}
    # Exterior direction names in order of first use cover every partition of three excursions.
    partitions=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
    geo={};allroutes={};representatives={25:{},26:{}};unmarked={25:set(),26:set()}
    by_layers={25:Counter(),26:Counter()};one=Counter();one_reps={};trials=0
    for ordered in permutations(components):
        for flips in product(*[(False,True) if len(c)>1 else (False,) for c in ordered]):
            parts=[c[::-1] if flip else c for c,flip in zip(ordered,flips)]
            ends=[(p[-1],t[0]) for p,t in zip(parts,parts[1:])]
            if len(parts[0])==1 and len(parts[-1])==1:
                for uv in ends:
                    if uv not in allroutes:allroutes[uv]=paths(*uv,F,False)
                for connectors in product(*(allroutes[uv] for uv in ends)):
                    trials+=1;q=join(parts,connectors,(0,0,0))
                    if induced(q,6):
                        length=len(q)-1;one[length]+=1;one_reps.setdefault(length,q)
            length=18+sum((u^v).bit_count() for u,v in ends)
            if length not in representatives:continue
            for uv in ends:
                if uv not in geo:geo[uv]=paths(*uv,F,True)
            for routes in product(*(geo[uv] for uv in ends)):
                for pattern in partitions:
                    q=join(parts,routes,pattern);assert len(q)==length+1
                    if not induced(q,8):continue
                    by_layers[length][max(pattern)+1]+=1
                    k=shape(q,True);unmarked[length].add(shape(q,False))
                    representatives[length].setdefault(k,dict(edges=length,vertices=q,exterior_coordinates=max(pattern)+1))
    result={}
    for length,table in representatives.items():
        classes=list(table.values())
        labelled={n:sum(v*perm(n-5,k) for k,v in by_layers[length].items() if k<=n-5) for n in range(6,10)}
        classes_by_n={n:sum(r["exterior_coordinates"]<=n-5 for r in classes) for n in range(6,10)}
        oldkeys={shape(r["vertices"],True) for r in old["cores"] if r["edges"]==length}
        assert oldkeys<=table.keys()
        result[length]=dict(orientation_and_exterior_renaming_classes=dict(by_layers[length]),labelled_oriented_in_fixed_face=labelled,
            marked_isometry_classes_by_dimension=classes_by_n,unmarked_isometry_classes=len(unmarked[length]),
            included_old_marked_classes=len(oldkeys),representatives=classes)
    assert all(v%2==0 for h in result.values() for v in h["labelled_oriented_in_fixed_face"].values())
    save(HERE/"short-scaffolds.json",dict(face=sorted(F),lengths=result,one_exterior_dimension=dict(
        candidate_connectors_examined=trials,all_oriented_containing_intervals=one,examples=one_reps)))
    print("One exterior direction:",trials,one)
    for d,r in result.items():print(d,r["marked_isometry_classes_by_dimension"],r["labelled_oriented_in_fixed_face"],r["included_old_marked_classes"])
if __name__=="__main__":main()
