"""Distinguish 188-edge windows of earlier snakes from other one-join parents."""
from collections import Counter
from descend import HERE,load,old


def main():
    sites,closed=old.closure()
    old_facets=set(sites)
    windows=set()
    for q in closed:
        for i in range(len(q)-188):windows.add(old.shape(q[i:i+189]))
    data=load(HERE/"level-1.json.gz")
    kinds=Counter();types={True:set(),False:set()};occurrences=Counter()
    for r in data["paths"]:
        q=r["path"];assert len(q)==189
        window=old.shape(q) in windows
        kinds[window]+=1
        for axis,side,f in old.sections(q):
            if f not in old_facets:
                types[window].add(f)
                occurrences[window]+=1
    assert types[True]|types[False]=={bytes(f["points"]) for f in data["facets"]}
    report=dict(distinct_seed_windows=len(windows),reachable_windows=kinds[True],
                other_parents=kinds[False],new_facet_occurrences_on_windows=occurrences[True],
                new_facet_occurrences_on_other_parents=occurrences[False],
                facets_only_from_windows=len(types[True]-types[False]),
                facets_from_both=len(types[True]&types[False]),
                facets_only_from_other_parents=len(types[False]-types[True]))
    old.save(HERE/"origins.json",report);print(report)


if __name__=="__main__":
    main()
