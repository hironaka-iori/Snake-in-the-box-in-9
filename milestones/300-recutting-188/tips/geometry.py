"""Resolve every mutually blocked arm pair and identify 191-edge donors missed by the 188 census."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
import sys

from extend import HERE, LAST, ROOT, ROUND, joined_paths, shape
sys.path.insert(0,str(ROUND))
from descend import old


def maps_between(q, arc):
    axes={}
    for x,y,u,v in zip(q,q[1:],arc,arc[1:]):
        a=(x^y).bit_length()-1;b=(u^v).bit_length()-1
        if a in axes and axes[a]!=b:
            return None
        axes[a]=b
    if len(set(axes.values()))!=len(axes):
        return None
    unused=iter(sorted(set(range(9))-set(axes.values())))
    perm=[axes[a] if a in axes else next(unused) for a in range(9)]
    def rotate(x):
        return sum(1<<perm[a] for a in range(9) if x>>a&1)
    delta=arc[0]^rotate(q[0])
    assert all(rotate(u)^delta==v for u,v in zip(q,arc))
    return perm,delta


def archive_signatures():
    rows=[]
    archive=json.loads((ROOT/"work/bank9.json").read_bytes())
    for i,r in enumerate(archive):
        q=r["vertex_sequence"]
        counts=Counter((a^b).bit_length()-1 for a,b in zip(q,q[1:]))
        ordered=sorted(counts.get(a,0) for a in range(9))
        if ordered[-1]>=50:
            rows.append(dict(row=i,first=q[0],last=q[-1],distance=(q[0]^q[-1]).bit_count(),
                             counts_by_axis=[counts.get(a,0) for a in range(9)],sorted_counts=ordered))
    assert len(rows)==4
    return rows


def main():
    coilfile=LAST.parent/"243-coil-opening/coil9.json"
    record,=json.loads(coilfile.read_bytes())["q9_rows"]
    coil=record["vertices"][:192]
    assert len(set(coil))==192
    arcs=defaultdict(list)
    for start in range(192):
        for sign in (1,-1):
            arc=[coil[(start+sign*j)%192] for j in range(189)]
            arcs[shape(arc)].append((start,sign))
    neighbours=[{v^(1<<i) for i in range(9)} for v in range(512)]
    cores={}
    residual={}
    wraps={}
    conflicts=Counter()
    for i,q in joined_paths(ROUND/"level-1.json.gz"):
        k=shape(q);cores[k]=i
        occupied=set(q)
        free=set(range(512))-occupied-set().union(*(neighbours[v] for v in q))
        def arms(tip):
            return [(a, b) for a in neighbours[tip]-occupied if neighbours[a]&occupied=={tip}
                    for b in neighbours[a]&free]
        left,right=arms(q[0]),arms(q[-1])
        if not left or not right:
            continue
        origin=[];wmap={}
        for start,sign in arcs.get(k,[]):
            arc=[coil[(start+sign*j)%192] for j in range(189)]
            mapping=maps_between(q,arc)
            if mapping is not None:
                perm,delta=mapping
                wmap[(start,sign)]=(perm,delta)
                origin.append([start,sign,perm,delta])
        matches=[]
        for a,b in left:
            for c,d in right:
                cross_b = b in neighbours[c]
                cross_d = d in neighbours[a]
                if b==d:
                    assert cross_b and cross_d
                typ=("same second site" if b==d else "two extra adjacencies" if cross_b and cross_d
                     else "one extra adjacency" if cross_b or cross_d else "compatible")
                conflicts[typ]+=1
                # Each shared second site w generates the induced coil a-P-c-w.
                shared=sorted({w for w in (b,d) if w in neighbours[a] and w in neighbours[c]})
                classes=[]
                for w in shared:
                    cycle=[a,*q,c,w]
                    assert len(set(cycle))==192 and all(neighbours[v]&set(cycle)=={cycle[j-1],cycle[(j+1)%192]} for j,v in enumerate(cycle))
                    hits=[]
                    for (start,sign),(perm,delta) in wmap.items():
                        def image(v):
                            return sum(1<<perm[h] for h in range(9) if v>>h&1)^delta
                        if [image(a),image(w),image(c)]==[coil[(start-sign)%192],coil[(start-2*sign)%192],coil[(start-3*sign)%192]]:
                            hits.append([start,sign])
                    classes.append([w,hits])
                    wraps[(i,a,c,w)]=bool(hits)
                matches.append(dict(left=[a,b],right=[c,d],type=typ,induced_coils=classes))
        residual[k]=dict(row=i,maps_to_published_arcs=origin,pairs=matches)
    missing=[]
    destinations={}
    for i,donor in enumerate(json.loads((ROOT/"work/bank9.json").read_bytes())):
        q=donor["vertex_sequence"]
        starts=[j for j in range(4) if shape(q[j:j+189]) in cores]
        if not starts:
            missing.append((i,q))
        destinations[i]=starts
    closed,_=old.closure()
    pattern_index={sites:i for i,sites in enumerate(closed)}
    missed={}
    def split(q):
        halves=[pattern_index.get(row) for a,s,row in old.sections(q)]
        return [halves[i:i+2] for i in range(0,18,2)]
    for i,q in missing:
        windows=[split(q[j:j+189]) for j in range(4)]
        whole=split(q)
        assert all(x is not None and y is not None for x,y in whole)
        assert all(x is None or y is None for row in windows for x,y in row)
        missed[i]=dict(whole=whole,window_splits=windows)
    result=dict(source_coil_sha256=sha256(coilfile.read_bytes()).hexdigest(),
                published_coil_distinct_188_arcs=len(arcs),residual_cores=len(residual),
                residual_equal_to_published_arcs=set(arcs)==set(residual),arm_conflicts=conflicts,
                induced_coil_incidents=len(wraps),incidents_isometric_to_published=sum(wraps.values()),
                certificates=list(residual.values()),recognised_188_windows_by_191=destinations,
                missing_191=missed,high_axis_191_signatures=archive_signatures())
    p=HERE/"geometry.json";p.write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print("arc classes",len(arcs),"residual",len(residual),"same",set(arcs)==set(residual),
          "pairs",dict(conflicts),"closed incidents",len(wraps),"published",sum(wraps.values()),"missing",list(missed))


if __name__=="__main__":
    main()
