"""Classify all longest native returns and all extensions of the two fixed arms."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip
import json

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
OLD=M/'329-moving-a-return-port'
DIRECT=HERE.parent
N=[{v^(1<<j) for j in range(8)} for v in range(256)]

def read(p):
    raw=p.read_bytes()
    return json.loads(gzip.decompress(raw) if p.suffix=='.gz' else raw)

def components(adjacency):
    unexplored=set(range(len(adjacency)))
    groups=[]
    while unexplored:
        queue=[min(unexplored)]
        unexplored.remove(queue[0])
        for v in queue:
            more=adjacency[v]&unexplored
            queue.extend(sorted(more))
            unexplored-=more
        groups.append(sorted(queue))
    return groups

def paths_after_extension(a,b,p,short):
    queue=[(tuple(a),tuple(b))]
    seen=set(queue)
    for x,y in queue:
        occupied=set(x+y)|set(p+short)
        for side,w in enumerate((x,y)):
            for j,tip in enumerate((w[0],w[-1])):
                for z in N[tip]-occupied:
                    if N[z]&occupied!={tip}:
                        continue
                    new=(z,)+w if j==0 else w+(z,)
                    pair=(new,y) if side==0 else (x,new)
                    if pair not in seen:
                        seen.add(pair)
                        queue.append(pair)
    return seen

def main():
    census=read(DIRECT/'census.json')
    a,b=census['fixed']
    paths=read(DIRECT/'maximum-59.json.gz')
    short,=read(DIRECT/'maximum-18.json.gz')
    key=lambda p:sum(1<<v for v in p)
    masks=[key(p) for p in paths]
    index={m:i for i,m in enumerate(masks)}
    assert len(index)==len(masks)==858
    old=read(OLD/'geometry/iterations/records-any.json.gz')
    initial=key(old['root_native_runs']['2'])
    old_masks=[initial]
    for row in old['states'][1:]:
        previous=old_masks[row['parent']]
        if row['run_index']==2:
            previous^=(1<<row['removed'])|(1<<row['added'])
        old_masks.append(previous)
    old_id={}
    for i,m in enumerate(old_masks):
        old_id.setdefault(m,i)
    assert len(old_id)==348
    # Removing the exchanged vertex from either support produces a common 35-site subset.
    deletion=defaultdict(list)
    for i,p in enumerate(paths):
        for v in p:
            deletion[masks[i]^(1<<v)].append(i)
    adj=[set() for p in paths]
    for group in deletion.values():
        for i,j in combinations(group,2):
            adj[i].add(j)
            adj[j].add(i)
    # An independent pairwise calculation checks the complete edge relation.
    assert all(((masks[i]^masks[j]).bit_count()==2)==(i in adj[j])
               for j in range(len(paths)) for i in range(j))
    groups=components(adj)
    orig={index[m] for m in old_id}
    old_component,=[g[0] for g in groups if set(g)==orig]
    # A setwise automorphism of the marked path preserves or reverses its order.
    axes=[(v^w).bit_length()-1 for v,w in zip(b,b[1:])]
    assert set(axes)==set(range(7))
    assert axes[0]==axes[5]==4 and axes[-1]==3 and axes[-6]==2
    archive=read(M/'330-lengthening-two-returns/sources/return-witness-191-18.json')
    archive_far={v-256 for v in archive['vertices'] if v>=256}
    digest=sha256((DIRECT/'maximum-59.json.gz').read_bytes()).hexdigest()
    original=index[initial]
    assert set(a+b+paths[original]+short+[42])=={v for v in archive['vertices'] if v<256}
    extended=defaultdict(list)
    placements=[]
    for i,p in enumerate(paths):
        for x,y in paths_after_extension(a,b,p,short):
            extended[(tuple(sorted(set(x)-set(a))),tuple(sorted(set(y)-set(b))))].append(i)
        # With 42 retained the interiors of all four components forbid their far mirrors.
        dead=set(a[:-1]+b[1:-1]+p[1:-1]+short[1:-1])
        ports={p[0],p[-1],short[0],short[-1]}
        losses=sorted(dead&archive_far)
        additions=sorted(ports-archive_far)
        nearest=min((masks[i]^m).bit_count()//2 for m in old_id)
        nearest_old=[j for m,j in old_id.items() if (masks[i]^m).bit_count()==2*nearest]
        placements.append(dict(id=i,old_id=old_id.get(masks[i]),tips=[p[0],p[-1]],
            exchanges_from_archive_support=(masks[i]^initial).bit_count()//2,
            minimum_replacements_from_old=nearest,nearest_old_ids=sorted(nearest_old),
            compulsory_archive_far_omissions=losses,compulsory_archive_far_insertions=additions))
    result=[]
    for group in groups:
        scored=lambda i:(len(placements[i]['compulsory_archive_far_omissions']),
                         len(placements[i]['compulsory_archive_far_insertions']),
                         placements[i]['exchanges_from_archive_support'],i)
        rep=min(group,key=scored)
        result.append(dict(first=group[0],size=len(group),members=group,
            edges=sum(len(adj[i]) for i in group)//2,old_members=len(orig&set(group)),
            degree_counts=dict(sorted(Counter(len(adj[i]) for i in group).items())),
            tip_pairs=len({tuple(sorted(placements[i]['tips'])) for i in group}),
            nearest_old_distance=min(placements[i]['minimum_replacements_from_old'] for i in group),
            favourable_archive_representative=rep))
    domains=[]
    for extra in ([],[42],[193],[42,193]):
        occupied=set(a+b+extra)
        allowed=set(range(256))-occupied-set.union(*(N[v] for v in occupied))
        domains.append(dict(extra=extra,remaining_sites=sorted(allowed),
             deleted_from_each_region=[sorted(set(r['sites'])-allowed) for r in census['regions']]))
    extensions=[dict(added_to_12=list(u),added_to_35=list(v),count=len(ids),ids=sorted(ids))
                for (u,v),ids in sorted(extended.items())]
    assert all(len(z['ids'])==len(set(z['ids'])) for z in extensions)
    output=dict(maximiser_sha256=digest,maximisers=len(paths),exchange_components=result,
        old_component=old_component,archive_long_index=original,
        stabiliser=[dict(output_bit_of_input_bit=list(range(8)),xor_after=0)],
        marked_axis_sequence=axes,extensions=extensions,extended_domains=domains,
        placements=placements)
    buf=(json.dumps(output,separators=(',',':'))+'\n').encode()
    (HERE/'classification.json.gz').write_bytes(gzip.compress(buf,mtime=0))
    print([(g['first'],g['size'],g['nearest_old_distance'],g['favourable_archive_representative'])
           for g in result])
    print('archive long index',original,'old component',old_component,'edges',sum(len(x) for x in adj)//2)
    print('extensions',[(z['added_to_12'],z['added_to_35'],z['count']) for z in extensions])
    print('added 193',next(z['ids'] for z in extensions if not z['added_to_12'] and z['added_to_35']))

if __name__=='__main__':
    main()
