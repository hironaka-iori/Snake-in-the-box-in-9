"""Verify the complete exchange graph by scanning each admissible added and removed site."""
from collections import Counter, deque
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ADJ = [{v ^ (1 << j) for j in range(8)} for v in range(256)]


def stored_masks(data):
    initial = tuple(frozenset(p) for k,p in sorted(data['root_native_runs'].items(),key=lambda kv:int(kv[0]))
                    if int(k) in data['movable_runs'])
    result = [initial]
    for r in data['states'][1:]:
        sides = list(result[r['parent']])
        j = data['movable_runs'].index(r['run_index'])
        assert r['removed'] in sides[j] and r['added'] not in set.union(set(),*sides)
        sides[j] = (sides[j]-{r['removed']})|{r['added']}
        result.append(tuple(sides))
    return result


def path_order(s):
    adj = {v:ADJ[v]&s for v in s}
    assert all(1<=len(ns)<=2 for ns in adj.values())
    a,b = sorted(v for v,ns in adj.items() if len(ns)==1)
    p = [a]
    while p[-1]!=b:
        nxt = adj[p[-1]]-set(p)
        assert len(nxt)==1
        p.append(next(iter(nxt)))
    assert set(p)==s
    return p


def closure_edges(masks, fixed):
    by_mask = {(a|b):i for i,(a,b) in enumerate(masks)}
    assert len(by_mask)==len(masks)
    edges = [set() for _ in masks]
    available = set(range(256))-fixed-set().union(*(ADJ[v] for v in fixed))
    for i,pair in enumerate(masks):
        for j,arm in enumerate(pair):
            p = path_order(arm)
            tips = {p[0],p[-1]}
            foreign = pair[1-j]
            fresh = available-arm-foreign-set().union(*(ADJ[v] for v in foreign))
            assert arm <= available and not any(ADJ[v]&foreign for v in arm)
            split = {u:set(p[:k]) for k,u in enumerate(p)}
            for x in fresh:
                hits = ADJ[x]&arm
                if not hits or len(hits)>3:
                    continue
                for u in arm:
                    remain = hits-{u}
                    if len(remain)!=(1 if u in tips else 2) or not remain <= tips|ADJ[u]:
                        continue
                    if u not in tips and not (remain & split[u] and remain - split[u]):
                        continue
                    new = (arm-{u})|{x}|foreign
                    assert new in by_mask
                    edges[i].add(by_mask[new])
    return edges


def necessary_drops(pair, far, gap):
    runs=[path_order(s) for s in pair]
    ports={v for p in runs for v in (p[0],p[-1])}
    dropped=far & {v for p in runs for v in p[1:-1]}
    new=ports-far
    eligible=(far-dropped) & set().union(*(ADJ[v] for v in ports))
    port_order=sorted(ports)
    dp={0:0}
    for x in eligible:
        needs=sum(1<<i for i,v in enumerate(port_order) if x in ADJ[v])
        for used,total in list(dp.items()):
            if not used & needs:
                k=used|needs
                dp[k]=max(dp.get(k,-1),total+1)
    minimum=max(len(dropped)+len(eligible)-max(dp.values()),len(new)-gap)
    return minimum,minimum+gap


def replay(name, source):
    data=json.loads(gzip.decompress((HERE/(name+'.json.gz')).read_bytes()))
    states=data['states']
    masks=stored_masks(data)
    fixed=set(v for k,p in data['root_native_runs'].items() if int(k) not in data['movable_runs'] for v in p)
    edges=closure_edges(masks,fixed)
    dist={0:0}
    queue=deque([0])
    while queue:
        i=queue.popleft()
        for j in edges[i]:
            assert i in edges[j]
            if j not in dist:
                dist[j]=dist[i]+1
                queue.append(j)
    assert len(dist)==len(states) and all(dist[i]==r['depth'] for i,r in enumerate(states))
    assert all(r['parent'] in edges[i] for i,r in enumerate(states) if i)
    far={v-256 for v in source['ordered_vertices'] if v>=256}
    gap=193-len(source['ordered_vertices'])
    ranks=[necessary_drops(pair,far,gap) for pair in masks]
    ranking={}
    for kind,allowed in (
        ('both_supports', [i for i,m in enumerate(masks) if all(x!=y for x,y in zip(m,masks[0]))]),
        ('both_tip_pairs',[i for i,r in enumerate(states) if all(x!=y for x,y in zip(r['ports'],states[0]['ports']))])):
        least=min(ranks[i][0] for i in allowed)
        ties=[i for i in allowed if ranks[i][0]==least]
        levels=sorted({ranks[i][0] for i in allowed})
        ranking[kind]=dict(count=len(allowed),minimum_drops=least,minimum_additions=least+gap,
                           shortest_representative=min(ties,key=lambda i:(dist[i],i)),state_ids=ties,
                           ids_by_minimum_drops={k:[i for i in allowed if ranks[i][0]==k] for k in levels})
    fibres=Counter(m[1] for m in masks)
    return dict(vertices=len(states),undirected_edges=sum(map(len,edges))//2,by_depth=dict(sorted(Counter(dist.values()).items())),
                distinct_pair_ports=len({tuple(map(tuple,r['ports'])) for r in states}),
                long_supports=len({x for x,y in masks}),short_supports=len(fibres),
                long_partners_per_short_support=sorted(fibres.values()),degree_distribution=dict(sorted(Counter(map(len,edges)).items())),
                length_192_port_bounds=ranking)


if __name__=='__main__':
    originals=json.loads((HERE.parent/'catalogue.json').read_bytes())
    summary={k:replay(k,originals[k]) for k in ('near190-any','records-any')}
    (HERE/'replay.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8',newline='\n')
    for k,s in summary.items():
        print(k,s['vertices'],s['undirected_edges'],
              {key:row['minimum_drops'] for key,row in s['length_192_port_bounds'].items()})
