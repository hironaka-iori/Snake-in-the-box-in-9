"""Share forbidden far sets across tip pairs using one selected pair per assignment."""
from collections import Counter,defaultdict
from functools import reduce
from itertools import combinations
import gzip
import json
from operator import and_,or_
from transversals import ALL,HERE,antichain,family,spaces,verts

def group_data(rows):
    grouped=defaultdict(list)
    for r in rows:
        grouped[r['pairs'][3]].append(r)
    return {p:(sub,*family(sub)) for p,sub in sorted(grouped.items())}

def combine(data):
    pairs=list(data)
    union=reduce(or_,(data[p][1] for p in pairs))
    # Keeping the per-pair minimal clauses suffices as a basis. A clause may
    # subsequently be strengthened by including further incompatible tip pairs.
    per_pair={}
    for p,(rows,possible,common,extras,cuts) in data.items():
        per_pair[p]=set(cuts)|{1<<v for v in verts(union^possible)}
    by_allowed=defaultdict(list)
    for c in sorted(set.union(*per_pair.values()),key=lambda t:(t.bit_count(),t)):
        allowed=tuple(p for p in pairs if any((c&r['U'])==c for r in data[p][0]))
        assert len(allowed)<len(pairs)
        by_allowed[allowed].append(c)
    # Under each fixed choice of tips the remaining inclusion-minimal terms
    # must reproduce its separately certified expression exactly.
    for p in pairs:
        surviving=[c for ds,cs in by_allowed.items() if p not in ds for c in cs]
        assert set(antichain(surviving))==per_pair[p]
    return union,by_allowed

def add_compatibility(formula,far_lits,pair_lits,data):
    """Add the exact compatibility condition. The caller chooses exactly one pair."""
    union,blocks=combine(data)
    assert set(pair_lits)==set(data)
    for v,z in far_lits.items():
        if not ((union>>v)&1):
            formula.clauses.append([-z])
    for allowed,terms in blocks.items():
        choices=[pair_lits[p] for p in allowed]
        if len(choices)>1 and len(terms)>1:
            y=formula.variable()
            formula.clauses.append([-y,*choices])
            choices=[y]
        for c in terms:
            vs=list(verts(c))
            if all(v in far_lits for v in vs):
                formula.clauses.append([*choices,*[-far_lits[v] for v in vs]])

def describe(data,full=False):
    union,blocks=combine(data)
    pairs=list(data)
    all_rows=sum((len(s[0]) for s in data.values()),0)
    separated=sum((union^s[1]).bit_count()+len(s[4]) for s in data.values())
    terms=sum(map(len,blocks.values()))
    add=sum(len(p)>1 and len(c)>1 for p,c in blocks.items())
    # The alternative one-selector-per-native scheme has one implication for
    # each additional impossible site peculiar to that selected native state.
    old=sum((union^r['U']).bit_count() for s in data.values() for r in s[0])
    result=dict(tip_pairs=pairs,native_choices=all_rows,union_available=union.bit_count(),
        separately_conditioned_clauses=separated,distinct_far_sets=terms,
        common_negative_clauses=len(blocks.get((),[])),different_tip_subsets=len(blocks),
        shared_membership_variables=add,shared_form_clauses=terms+add,
        native_selector_impermissible_site_implications=old)
    if full:
        result.update(unavailable_sites=list(verts(ALL^union)),blocks=[
            dict(allowed_pairs=allowed,forbidden_if_other_pair=[list(verts(c)) for c in terms])
            for allowed,terms in blocks.items()])
    return result

def anchor_certificate(data):
    neighbours=defaultdict(set)
    for pair in data:
        left,right=sorted(pair,key=lambda v:v.bit_count()%2)
        assert left.bit_count()%2==0 and right.bit_count()%2==1
        neighbours[left].add(right)
    match={}
    def augment(left,seen):
        for right in sorted(neighbours[left]-seen):
            if right in seen:
                continue
            seen.add(right)
            if right not in match or augment(match[right],seen):
                match[right]=left
                return True
        return False
    for left in sorted(neighbours):
        augment(left,set())
    matching=sorted([left,right] for right,left in match.items())
    assert len({v for edge in matching for v in edge})==2*len(matching)
    assert all(tuple(sorted(edge)) in data for edge in matching)
    # All even tips cover the graph, and a disjoint matching supplies the equal lower bound.
    assert len(matching)==len(neighbours)
    return dict(anchors=sorted(neighbours),disjoint_tip_pairs=matching,
                minimum_number_of_common_tip_groups=len(matching))

def main():
    data=group_data([r for r in spaces() if not r['old']])
    remaining=set(data)
    partition=[]
    while remaining:
        counts=Counter(v for p in remaining for v in p)
        a=min(counts,key=lambda v:(-counts[v],v))
        ps=sorted(p for p in remaining if a in p)
        remaining.difference_update(ps)
        partition.append(dict(anchor=a,**describe({p:data[p] for p in ps},True)))
    examples=[dict(anchor=a,**describe({p:s for p,s in data.items() if a in p},True)) for a in (29,75,125)]
    all_groups=describe(data,True)
    report=dict(labels='Q8 projections of opposite vertices',all_92=all_groups,
                anchor_optimality=anchor_certificate(data),
                star_partition=partition,overlapping_star_examples=examples)
    raw=(json.dumps(report,separators=(',',':'))+'\n').encode()
    (HERE/'grouped.json.gz').write_bytes(gzip.compress(raw,mtime=0))
    print('all', {k:v for k,v in all_groups.items() if k not in ('blocks','unavailable_sites','tip_pairs')})
    print('stars',len(partition),[(s['anchor'],len(s['tip_pairs']),s['native_choices'],
              s['shared_form_clauses'],s['native_selector_impermissible_site_implications']) for s in examples])

if __name__=='__main__':
    main()
