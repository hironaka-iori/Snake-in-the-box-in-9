"""Separate the independent native choices and derive far-segment transfers to Round 334."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import gzip
import json
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/'334-rebuilding-all-long-returns/geometry'))
from transversals import ALL,family,minimal_transversals
from grouped import describe
from spaces import N,mask,verts


def inputs():
    census=M/'331-rebuilding-the-longer-return'
    data=json.loads((census/'census.json').read_bytes())
    a,b=data['fixed']
    sites=set(data['regions'][0]['sites'])
    partial=[[v] for v in sites]
    for length in range(12):
        partial=[p+[w] for p in partial for w in (N[p[-1]]&sites)-set(p)
                 if not N[w].intersection(p[:-1])]
    shorts=sorted(p for p in partial if p[0]<p[-1])
    assert len(shorts)==11
    target,=json.loads(gzip.decompress((census/'maximum-18.json.gz').read_bytes()))
    longs=json.loads(gzip.decompress((census/'maximum-59.json.gz').read_bytes()))
    return [42]+a,b,shorts,longs,target


def variants(paths):
    groups=defaultdict(list)
    for i,path in enumerate(paths):
        groups[tuple(sorted((path[0],path[-1])))].append(i)
    rows=[]
    for tips,ids in sorted(groups.items()):
        interiors=[set(paths[i][1:-1]) for i in ids]
        compulsory=set.intersection(*interiors)
        changing=[mask(s-compulsory) for s in interiors]
        cuts=list(minimal_transversals(changing))
        # Every cut meets every support, and each of its one-vertex deletions misses one.
        assert all(all(c&s for s in changing) and
                   all(any(not ((c^(1<<v))&s) for s in changing) for v in verts(c)) for c in cuts)
        # Dualisation recovers the distinct, equal-size native support differences exactly.
        assert set(minimal_transversals(cuts))==set(changing)
        rows.append(dict(tips=tips,placement_ids=ids,common_interiors=sorted(compulsory),
                         far_prohibitions=[list(verts(c)) for c in cuts]))
    return rows


def shared(rows, paths):
    data={}
    for row in rows:
        allowed=[dict(U=ALL^mask(paths[i][1:-1])) for i in row['placement_ids']]
        data[tuple(row['tips'])]=(allowed,*family(allowed))
    return describe(data,full=True)


def induced_routes(start,end,limit):
    def extend(p):
        if p[-1]==end:
            yield p
            return
        for v in N[p[-1]]-set(p):
            if len(p)+(v^end).bit_count()>limit or N[v].intersection(p[:-1]):
                continue
            yield from extend(p+[v])
    return extend([start])


def forest(native,far):
    occupied=native|{v+256 for v in far}
    adj={v:occupied.intersection(v^(1<<j) for j in range(9)) for v in occupied}
    if any(len(s)>2 for s in adj.values()):
        return False
    unseen=occupied.copy()
    while unseen:
        component=[unseen.pop()]
        degrees=0
        for v in component:
            degrees+=len(adj[v])
            following=adj[v]&unseen
            unseen-=following
            component.extend(following)
        if degrees!=2*(len(component)-1):
            return False
    return True


def transfer(a,b,shorts,longs,target):
    result=[]
    for i,path in enumerate(shorts):
        shared,={path[0],path[-1]}&{target[0],target[-1]}
        old,={path[0],path[-1]}-{shared}
        new,={target[0],target[-1]}-{shared}
        # A newly forbidden mirror at the old port may disappear with the deleted route.
        # Existing native interiors already have absent mirrors.
        added_interiors=set(target[1:-1])-set(path[1:-1])
        near_routes=list(induced_routes(old,new,5))
        universal=[]
        for p in near_routes:
            if len(p)==2:
                universal.append(dict(route=p,must_be_absent=sorted(added_interiors-set(p[:-1]))))
        cases=[]
        for j in (378,408,563,565):
            long=longs[j]
            source=set(a+b+path+long)
            force={path[0],path[-1],long[0],long[-1]}
            kept=[]
            for p in near_routes:
                required=force|set(p)
                vacate=added_interiors-set(p[:-1])
                if vacate&required or not forest(source,required):
                    continue
                kept.append(dict(route=p,must_be_absent=sorted(vacate)))
            cases.append(dict(long=j,patterns=kept))
        result.append(dict(short=i,old_tip=old,new_tip=new,shared_tip=shared,
                           minimum_distance=(old^new).bit_count(),
                           universal_191_ceiling=universal,four_187_ceilings=cases))
    return result


def tip_squares(a,b,shorts,longs,target):
    target_native=set(a+b+target).union(*longs)
    table=[]
    for i,t,u in ((0,160,161),(2,186,178)):
        assert set(target)-set(shorts[i])=={u}
        source_interiors=set(a[1:-1]+b[1:-1]+shorts[i][1:-1])
        for z in sorted(N[t]-{u}-source_interiors):
            shifted=z^t^u
            assert shifted not in target_native
            table.append(dict(short=i,old_tip=t,new_tip=u,first_horizontal=z,shifted=shifted,
                              neighbours_new=sorted(N[u]-{t,shifted}),
                              neighbours_shifted=sorted(N[shifted]-{u,z})))
    return table


def main():
    a,b,shorts,longs,target=inputs()
    s=variants(shorts)
    l=variants(longs)
    assert len(s)==6 and len(l)==140 and len(shorts)*len(longs)==9438
    short_domain=set().union(*(set(p) for p in shorts),set(target))
    long_domain=set().union(*(set(p) for p in longs))
    assert not short_domain.intersection(long_domain)
    assert all(not N[v].intersection(long_domain) for v in short_domain)
    anchored=[g for g in l if 75 in g['tips']]
    assert len(anchored)==10 and sum(len(g['placement_ids']) for g in anchored)==38
    data=dict(labels='Projected opposite coordinates, 0 to 255',short_groups=s,long_groups=l,
              tip_75_groups=anchored,tip_75_conditional_long_clauses=shared(anchored,longs),
              conditional_short_clauses=shared(s,shorts),
              canonical_shorts=shorts,maximal_short=target,transfers=transfer(a,b,shorts,longs,target),
              square_residuals=tip_squares(a,b,shorts,longs,target))
    (HERE/'ports.json.gz').write_bytes(gzip.compress(
        (json.dumps(data,separators=(',',':'))+'\n').encode(),mtime=0))
    print('Long prohibition sizes',dict(sorted(Counter(len(c) for g in l for c in g['far_prohibitions']).items())))
    for key in ('tip_75_conditional_long_clauses','conditional_short_clauses'):
        r=data[key]
        print(key,{k:r[k] for k in ('distinct_far_sets','shared_membership_variables','shared_form_clauses')})
    for r in data['transfers']:
        print(r['short'],r['minimum_distance'],r['universal_191_ceiling'],
              [len(k['patterns']) for k in r['four_187_ceilings']])


if __name__=='__main__':
    main()
