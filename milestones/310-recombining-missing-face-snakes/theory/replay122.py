"""Independently exclude each template pair by hitting individual claws and cycles."""
from collections import Counter
from functools import lru_cache
import json
import sys
from pathlib import Path
from chart_orbits import quotient, stabiliser

HERE=Path(__file__).resolve().parent
OLD=HERE.parents[1]/"308-rebuilding-two-arms"/"theory"
sys.path.insert(0,str(OLD))
from saturated import Cube

HALF=(1<<128)-1
NEAR=[sum(1<<(x^(1<<j)) for j in range(8)) for x in range(256)]


def bits(m):
    while m:
        p=m&-m;yield p;m^=p


def components(g):
    unseen=g
    while unseen:
        f=unseen&-unseen;part=f;unseen^=f
        while f:
            p=f&-f;f^=p
            n=NEAR[p.bit_length()-1]&unseen
            unseen^=n;part|=n;f|=n
        yield part


@lru_cache(None)
def path_options(word,la,lb):
    # Scan a path from one end, counting completed runs and short runs.
    states={(0,0,0,0,0)}
    for side in word:
        new=set()
        for a,b,c,s,l in states:
            new.add((a,b,c,s,min(3,l+1)))
            if a+(1-side)<=la and b+side<=lb:
                new.add((a+(1-side),b+side,c+(l>0),s+(0<l<3),0))
        states=new
    return {(a,b,c+(l>0),s+(0<l<3)) for a,b,c,s,l in states}


def deletion_budget(parts,da,db):
    sizes=sorted(p.bit_count() for p,e in parts)
    room=da+db;erased=0
    # da and db here are deletions still available; final allowance
    # for outside vertices is supplied separately by the caller.
    for size in sizes:
        if size>room:break
        room-=size;erased+=1
    return sizes,erased


def possible(g0):
    original=list(components(g0))
    sizes=sorted(x.bit_count() for x in original)
    room=8;erased=0
    for s in sizes:
        if s>room:break
        room-=s;erased+=1
    if len(sizes)-erased>26 or sum(s<=2 for s in sizes)-erased>6:return False
    constraints=[]
    for p in bits(g0):
        n=NEAR[p.bit_length()-1]&g0
        if n.bit_count()==3:
            constraints.append(n|p)
    # A square crossing the layer boundary persists unless one
    # of its four vertices is removed.
    common=(g0&HALF)&(g0>>128)
    for p in bits(common):
        for q in bits(NEAR[p.bit_length()-1]&common):
            if q>p:
                edge=p|q;constraints.append(edge|(edge<<128))
    constraints=tuple(constraints)
    @lru_cache(None)
    def visit(holes):
        a=(holes&HALF).bit_count();b=(holes>>128).bit_count()
        if a>4 or b>4:return False
        remaining=[c for c in constraints if not(c&holes)]
        if remaining:
            options=[c&((HALF if a<4 else 0)|((HALF<<128) if b<4 else 0)) for c in remaining]
            options.sort(key=int.bit_count)
            packed=0;needed=0
            for c in options:
                if not c:return False
                if not(c&packed):needed+=1;packed|=c
            if needed>8-a-b:return False
            return any(visit(holes|v) for v in bits(options[0]))
        g=g0^holes;paths=[];cycles=[]
        for part in components(g):
            ends=[p for p in bits(part) if (NEAR[p.bit_length()-1]&part).bit_count()<2]
            if not ends:
                cycles.append(part)
            else:paths.append((part,ends[0]))
        if cycles:
            if len(cycles)>8-a-b:return False
            part=min(cycles,key=int.bit_count)
            return any(visit(holes|v) for v in bits(part) if (a<4 if v&HALF else b<4))
        for final_a in range(max(3,a),5):
            for final_b in range(max(3,b),5):
                add=final_a+final_b-6
                la=final_a-a;lb=final_b-b
                sizes,erased=deletion_budget(paths,la,lb)
                if len(sizes)-erased>24+add or sum(s<=2 for s in sizes)-erased>2+2*add:continue
                dp={(0,0,0,0)}
                for part,p in paths:
                    word=[];rest=part
                    while p:
                        word.append(int(bool(p>>128)));rest^=p
                        p=NEAR[p.bit_length()-1]&rest
                    opts=path_options(min(tuple(word),tuple(reversed(word))),la,lb)
                    dp={(a1+a2,b1+b2,c1+c2,s1+s2) for a1,b1,c1,s1 in dp
                        for a2,b2,c2,s2 in opts if a1+a2<=la and b1+b2<=lb
                        and c1+c2<=24+add and s1+s2<=2+2*add}
                    if not dp:break
                if any(x==la and y==lb for x,y,_,_ in dp):return True
        return False
    ans=visit(0);visit.cache_clear()
    return ans


def main():
    q=Cube(7);q8=Cube(8)
    sat=json.loads((OLD/"saturated.json").read_bytes())["7"]["orbits"]
    reps=[int(x["mask"]) for x in sat]
    allm=set().union(*(q.orbit(x) for x in reps));assert len(allm)==9424
    outcomes=[]
    for i,a in enumerate(reps):
        result=Counter();examples=[]
        for b,n in quotient(allm,stabiliser(q,a)):
            g=a|(b<<128)
            if not((a&b)&(q.degree_two(a)|q.degree_two(b))) and q8.forest(g):kind="saturated"
            elif possible(g):kind="unresolved";examples.append(str(b))
            else:kind="excluded"
            result[kind+"_relative"]+=1;result[kind+"_labelled_upper"]+=n
        assert sum(result[k] for k in result if k.endswith("labelled_upper"))==9424
        outcomes.append(dict(template=str(a),counts=dict(result),survivors=examples))
        print(i,result,flush=True)
    (HERE/"replay122.json").write_text(json.dumps(outcomes,indent=2)+"\n")


if __name__=="__main__":main()
