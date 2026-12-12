"""Classify projected opposite-facet completion spaces for the exact +42 native support."""
from collections import Counter,defaultdict
import gzip
from itertools import permutations,product
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
PREV=M/'331-rebuilding-the-longer-return'
def read(p):
    raw=p.read_bytes()
    return json.loads(gzip.decompress(raw) if p.suffix=='.gz' else raw)

N=[{v^(1<<a) for a in range(8)} for v in range(256)]
def mask(S):
    return sum(1<<v for v in S)
def verts(b):
    while b:
        x=b&-b
        b^=x
        yield x.bit_length()-1
def pair(p):
    return tuple(sorted((p[0],p[-1])))

def spaces():
    a,b=read(PREV/'census.json')['fixed']
    a=[42]+a
    s,=read(PREV/'maximum-18.json.gz')
    longs=read(PREV/'maximum-59.json.gz')
    olddata=read(PREV/'geometry/classification.json.gz')
    old=next(set(g['members']) for g in olddata['exchange_components'] if g['first']==olddata['old_component'])
    result=[]
    for i,p in enumerate(longs):
        runs=(a,b,s,p)
        pairs=tuple(pair(q) for q in runs)
        interior=set(v for q in runs for v in q[1:-1])
        optional=set(pairs[0]+pairs[1])
        forced=set(pairs[2]+pairs[3])
        assert all(not N[v]&forced for v in forced)
        # The compulsory vertices in the far facet are initially isolated from one another.
        # Joining both ends of either required run already closes a cycle.
        available={v for v in range(256) if v not in interior and
            len(N[v]&forced)+(v in optional)<=2 and not any(N[v]>=set(q) for q in pairs[2:])}
        result.append(dict(i=i,old=i in old,pairs=pairs,forbidden=mask(interior),U=mask(available)))
    return result

def base_group(pairs):
    source=pairs[0]+pairs[1]
    def blocks(s):
        b=defaultdict(list)
        for j in range(8):
            b[tuple((v^s[0])>>j&1 for v in s[1:])].append(j)
        return b
    left=blocks(source)
    group=[]
    for ps in permutations(pairs[:2]):
        for k,h in product((1,-1),repeat=2):
            target=ps[0][::k]+ps[1][::h]
            right=blocks(target)
            if any(len(right[t])!=len(z) for t,z in left.items()):
                continue
            for images in product(*(permutations(right[t]) for t in left)):
                send=dict((j,x) for z,im in zip(left.values(),images) for j,x in zip(z,im))
                f=lambda v:sum(((v>>j)&1)<<x for j,x in send.items())
                shift=target[0]^f(source[0])
                table=tuple(shift^f(v) for v in range(256))
                group.append(dict(bits=[send[j] for j in range(8)],xor=shift,table=table))
    return group

def signature(pairs):
    return tuple(sorted(pairs[2:]))

def images(rows,group):
    by_port=defaultdict(list)
    for r in rows:
        by_port[signature(r['pairs'])].append(r)
    for r in rows:
        for k,g in enumerate(group):
            t=g['table']
            ports=tuple(sorted(tuple(sorted(t[x] for x in pair)) for pair in r['pairs'][2:]))
            if ports not in by_port:
                continue
            u=mask(t[v] for v in verts(r['U']))
            for s in by_port[ports]:
                yield r,s,k,u

def marked_graph(r):
    # Four auxiliary vertices encode the matching of native tips after contraction.
    U=set(verts(r['U']))
    pairs=r['pairs']
    tips={v:(2 if i<2 else 3) for i,pair in enumerate(pairs) for v in pair}
    sites=sorted(U|tips.keys())
    index={v:i for i,v in enumerate(sites)}
    adj=[[] for _ in range(len(sites)+4)]
    labels=[]
    for v in sites:
        adj[index[v]]=[index[w] for w in sorted(N[v]&U)] if v in U else []
        labels.append(tips.get(v,1) if v in U else 4)
    for j,pair in enumerate(pairs):
        z=len(sites)+j
        labels.append(5+(j>=2))
        for v in pair:
            adj[z].append(index[v])
            adj[index[v]].append(z)
    return adj,labels

def refinement(rows):
    graphs=[marked_graph(r) for r in rows]
    colours=[g[1] for g in graphs]
    counts=[]
    collisions=[]
    for _ in range(7):
        labels={}
        updated=[]
        groups=defaultdict(list)
        for i,((adj,_),old) in enumerate(zip(graphs,colours)):
            current=[]
            for j,ns in enumerate(adj):
                key=(old[j],tuple(sorted(old[w] for w in ns)))
                current.append(labels.setdefault(key,len(labels)))
            groups[tuple(sorted(Counter(current).items()))].append(i)
            updated.append(current)
        counts.append(len(groups))
        colours=updated
        collisions=[ids for ids in groups.values() if len(ids)>1]
        if not collisions:
            break
    return counts,collisions

def main():
    rows=spaces()
    group=base_group(rows[0]['pairs'])
    limits={378:187,383:191}
    unconditional=[]
    requirements=defaultdict(list)
    pairs=Counter()
    for r,s,k,u in images(rows,group):
        if r['i']==s['i']:
            continue
        extra=u&s['forbidden']
        pairs[(r['i'],s['i'])]+=1
        if not extra:
            unconditional.append([r['i'],s['i'],k])
        if s['i'] not in limits:
            continue
        t=group[k]['table']
        pre=[v+256 for v in verts(r['U']) if (extra>>t[v])&1]
        requirements[r['i']].append(dict(certified_target=s['i'],map=k,
            required_at_least_one_far=pre,upper_if_all_absent=limits[s['i']]))
    counts,collisions=refinement(rows)
    result=dict(coordinate_isometries=[dict(bits=g['bits'],xor=g['xor']) for g in group],
        distinct_marked_graph_signatures_after_round=counts,
        unresolved_marked_graph_equivalence=collisions,
        unconditional_transfers=unconditional,
        transfers_to_certified_targets=dict(sorted(requirements.items())),
        usable_site_counts=dict(Counter(r['U'].bit_count() for r in rows)),
        four_pairs=[dict(i=r['i'],pairs=r['pairs'],sites=list(verts(r['U']))) for r in rows if r['i'] in (378,408,563,565)],
        quartet_isometries=[dict(source=i,target=j,isometries=n)
            for (i,j),n in pairs.items() if {i,j}<={378,408,563,565}])
    (HERE/'spaces.json').write_text(json.dumps(result,indent=2)+'\n')
    print('base group',len(group),'classes',counts,'collisions',len(collisions),'transfers',len(unconditional))
    print('conditional',[(i,len(rows)) for i,rows in requirements.items()][:25],len(requirements))

if __name__=='__main__':
    main()
