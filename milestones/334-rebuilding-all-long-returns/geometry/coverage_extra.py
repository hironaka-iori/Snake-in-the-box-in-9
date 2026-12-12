"""Classify native additions with the two fixed arms contained and both designated returns exact."""
from collections import defaultdict
from itertools import combinations
import json
from coverage import HERE, R331, read
from coverage_formulas import ADJ

def induced_components(sites):
    adj={v:set(ADJ[v])&sites for v in sites}
    if any(len(n)>2 for n in adj.values()):
        return None
    left=set(sites)
    components=[]
    while left:
        queue=[left.pop()]
        degrees=0
        for v in queue:
            degrees+=len(adj[v])
            more=adj[v]&left
            queue.extend(more)
            left-=more
        if degrees!=2*(len(queue)-1):
            return None
        components.append(set(queue))
    return components

def generate():
    a,b=read(R331/'census.json')['fixed']
    short,=read(R331/'maximum-18.json.gz')
    longer=read(R331/'maximum-59.json.gz')
    by_state={(x,y):defaultdict(list) for x in (False,True) for y in (False,True)}
    for i,w in enumerate(longer):
        frozen=set(a+b+short+w)
        # Interior sites of every arm are saturated. The designated tips must
        # cross, so these too may acquire no further native neighbour.
        forbidden=set(a[1:-1]+b[1:-1]+short+w)
        possible=sorted(v for v in range(256) if v not in frozen and not forbidden.intersection(ADJ[v]))
        counts=defaultdict(set)
        for n in range(len(possible)+1):
            for extra in combinations(possible,n):
                occ=frozen|set(extra)
                runs=induced_components(occ)
                if runs is None:
                    continue
                solitary={next(iter(q)) for q in runs if len(q)==1}
                if len(solitary)>2:
                    continue
                x=42 in extra
                y=193 in extra
                extended_a=set(a)|({42} if x else set())
                extended_b=set(b)|({193} if y else set())
                expected=[extended_a,extended_b,set(short),set(w),*({v} for v in solitary)]
                assert len(runs)==len(expected) and all(q in runs for q in expected)
                assert solitary==set(extra)-{42,193}
                assert not set(ADJ[42])&solitary and not set(ADJ[42])&{short[0],short[-1],w[0],w[-1]}
                assert set(ADJ[42])&occ=={34}
                counts[(x,y)].add(tuple(sorted(solitary)))
                by_state[(x,y)][tuple(sorted(solitary))].append(i)
        # Independently obtain the same candidates from the two possible attached
        # sites and the complement of the closed neighbourhood of each native core.
        for x,y in by_state:
            extra=({42} if x else set())|({193} if y else set())
            core=frozen|extra
            if y and (set(ADJ[193])&frozen)!={201}:
                assert (x,y) not in counts
                continue
            unattached=sorted(set(range(256))-core-set().union(*(set(ADJ[v]) for v in core)))
            assert len(unattached)<=2 and all(v not in ADJ[u] for u,v in combinations(unattached,2))
            all_subsets={s for k in range(len(unattached)+1) for s in combinations(unattached,k)}
            assert all_subsets==counts[(x,y)]
            if y:
                protected={short[0],short[-1],w[0],w[-1],*unattached}
                assert set(ADJ[193])&core=={201} and not set(ADJ[193])&protected
        assert counts[(False,False)]==counts[(True,False)]
        assert counts.get((False,True))==counts.get((True,True))
    states=[]
    for (x,y),groups in by_state.items():
        eligible=groups[()]
        options=[]
        by_complete_domain=defaultdict(list)
        for i in eligible:
            domain=tuple(sorted({v for s,ids in groups.items() if i in ids for v in s}))
            by_complete_domain[domain].append(i)
        for ends,ids in sorted(groups.items()):
            if not ends:
                continue
            options.append(dict(native_singletons=list(ends),opposite_endpoint_projections=list(ends),
                full_opposite_endpoint_vertices=[256+v for v in ends],long_indices=ids,
                base_threshold_for_length_192=192-len(ends)))
        states.append(dict(site_42=x,site_193=y,base_configurations=len(eligible),
            total_candidate_occupations=sum(map(len,groups.values())),
            additional_occupations=sum(len(ids) for s,ids in groups.items() if s),
            singletons_by_count={str(k):sum(len(ids) for e,ids in groups.items() if len(e)==k) for k in (0,1,2)},
            maximal_free_site_sets=[dict(sites=list(s),long_indices=ids) for s,ids in sorted(by_complete_domain.items())],
            endpoint_decision_groups=options))
    assert min((a^b).bit_count() for a in (34,42) for b in (201,193))==5
    return dict(site_labels='Native and projected opposite labels use 0--255; full opposite labels use 256--511.',
             maximum_long_placements=len(longer),native_neighbours_of_42=list(sorted(ADJ[42])),
             native_neighbours_of_193=list(sorted(ADJ[193])),
             optional_arm_ends_before_extension=[a[0],a[-1],b[0],b[-1]],
             total_candidate_occupations=sum(s['total_candidate_occupations'] for s in states),states=states)

if __name__=='__main__':
    d=generate()
    (HERE/'extra.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
    print([(s['site_42'],s['site_193'],s['singletons_by_count']) for s in d['states']])
