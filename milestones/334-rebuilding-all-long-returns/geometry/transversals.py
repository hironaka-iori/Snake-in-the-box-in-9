"""Eliminate the native support selectors for a specified set of longer returns."""
from collections import Counter,defaultdict
from functools import lru_cache,reduce
import gzip
import json
from operator import and_,or_
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/'333-releasing-a-second-connector'/'geometry'))
from spaces import spaces,verts

ALL=(1<<256)-1
def antichain(masks):
    seen={}
    for s in sorted(set(masks),key=lambda z:(z.bit_count(),z)):
        if not any(t&s==t for t in seen):
            seen[s]=None
    return tuple(seen)

def minimal_transversals(constraints):
    candidates=(0,)
    for requirement in antichain(constraints):
        new=set()
        for s in candidates:
            if s&requirement:
                new.add(s)
            else:
                new.update(s|(1<<v) for v in verts(requirement))
        candidates=antichain(new)
    return candidates

def family(rows):
    assert rows
    possible=reduce(or_,(r['U'] for r in rows))
    common=reduce(and_,(r['U'] for r in rows))
    extras=[possible^r['U'] for r in rows]
    cuts=minimal_transversals(extras)
    return possible,common,extras,cuts

def main():
    rows=[r for r in spaces() if not r['old']]
    groups=defaultdict(list)
    for r in rows:
        groups[r['pairs'][3]].append(r)
    records=[]
    stats=Counter()
    for pair,sub in sorted(groups.items()):
        possible,common,extras,cuts=family(sub)
        lengths=Counter(c.bit_count() for c in cuts)
        stats.update(lengths)
        records.append(dict(tips=pair,placement_ids=[r['i'] for r in sub],
                common_impossible=list(verts(ALL^possible)),
                variable_sites=list(verts(possible^common)),
                cuts=[list(verts(c)) for c in cuts],degree_counts=dict(sorted(lengths.items()))))
    output=dict(native_placements=len(rows),tip_pairs=len(groups),labels='Q8 projections of opposite vertices',
                groups=records)
    raw=(json.dumps(output,separators=(',',':'))+'\n').encode()
    (HERE/'transversals.json.gz').write_bytes(gzip.compress(raw,mtime=0))
    maxs=Counter(max(r['degree_counts'],default=0) for r in records)
    print('maxima',maxs,'clause counts',stats,'groups',len(groups))
    print('highest clause count',sorted([(len(r['cuts']),r['tips']) for r in records],reverse=True)[:8])

if __name__=='__main__':
    main()
