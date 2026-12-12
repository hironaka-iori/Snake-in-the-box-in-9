"""Match exact native supports and compare their complete internal far connectors."""
from collections import Counter,defaultdict
from itertools import groupby,permutations
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/'330-lengthening-two-returns/comparison'))
from alignment import inputs,signatures


def facets(p,n):
    for axis in range(n):
        groups=[list(g) for _,g in groupby(p,lambda v:(v>>axis)&1)]
        for side in (0,1):
            native=[i for i,g in enumerate(groups) if (g[0]>>axis)&1==side]
            internal=[i for i in native if i not in (0,len(groups)-1)]
            if len(native)<3 or len(internal)<2:
                continue
            lengths=tuple(sorted(len(groups[i]) for i in native))
            comps={frozenset(groups[i]) for i in native}
            far={frozenset(g) for i,g in enumerate(groups) if i not in native and i not in (0,len(groups)-1)}
            yield dict(axis=axis,side=side,groups=groups,native=native,internal=internal,
                       lengths=lengths,comps=comps,far=far)


def seq_map(n,a0,t0,axes,tuples):
    for perm in permutations(sorted(set(range(n))-set(tuples))):
        d=dict(zip(axes,tuples))|dict(zip(sorted(set(range(n))-set(axes)),perm))
        table=[0]
        for i in range(n):
            table += [v^(1<<d[i]) for v in table]
        shift=table[a0]^t0
        yield [d[i] for i in range(n)],shift,[v^shift for v in table]


def compare(n):
    parents,opts=inputs(n)
    index=defaultdict(list)
    for tname,p in opts.values():
        for f in facets(p,n):
            for j in f['native']:
                g=f['groups'][j]
                if len(g)!=f['lengths'][-1]:continue
                for w in (g,g[::-1]):
                    sig,used=signatures(w)
                    index[f['lengths'],sig].append((f,tname,p,w[0],used))
    rows=[]
    for pname,p in parents.values():
        for f in facets(p,n):
            a=next(f['groups'][i] for i in f['native'] if len(f['groups'][i])==f['lengths'][-1])
            sig,used=signatures(a)
            matches=[]
            for target,name,q,anchor,tu in index[f['lengths'],sig]:
                for images,shift,table in seq_map(n,a[0],anchor,[f['axis']]+used,[target['axis']]+tu):
                    old={frozenset(table[u] for u in s) for s in f['comps']}
                    if old!=target['comps']:continue
                    # Retain all existing internal native roles. A native end
                    # of the parent may become internal when a far tail grows.
                    inside={frozenset(target['groups'][j]) for j in target['internal']}
                    if any(frozenset(table[v] for v in f['groups'][i]) not in inside for i in f['internal']):
                        continue
                    oldfar={frozenset(table[u] for u in s) for s in f['far']}
                    keep=oldfar & target['far']
                    matches.append(dict(optimum=name,target_path=q,placed_parent=[table[v] for v in p],
                                target_axis=target['axis'],target_side=target['side'],shift=shift,
                                axis_images=images,retained=len(keep),released=len(oldfar)-len(keep),
                                source_lengths=[len(g)-1 for g in f['groups']],
                                target_lengths=[len(g)-1 for g in target['groups']],
                                before_far_ends=int(0 not in f['native'])+int(len(f['groups'])-1 not in f['native']),
                                after_far_ends=int(0 not in target['native'])+int(len(target['groups'])-1 not in target['native'])))
            if not matches:continue
            changes=min(r['released'] for r in matches)
            ideal=max((r for r in matches if r['released']==changes),key=lambda r:(r['after_far_ends'],len(r['source_lengths'])))
            rows.append(dict(source=pname,source_axis=f['axis'],source_side=f['side'],edges=len(p)-1,
                             internal_native=len(f['internal']),native_count=len(f['native']),old_connectors=len(f['far']),
                             minimum_released_at_optimum=changes,matching_placements=len(matches),
                             released_histogram=dict(sorted(Counter(r['released'] for r in matches).items())),
                             example=ideal))
    return rows


if __name__=='__main__':
    for n in map(int,sys.argv[1:] or [6,7]):
        rows=compare(n)
        print(n,len(rows),Counter((r['edges'],r['minimum_released_at_optimum']) for r in rows))
        candidates=[r for r in rows if r['minimum_released_at_optimum']==2]
        candidates.sort(key=lambda r:(r['edges'],r['native_count']>=4,
                         r['example']['before_far_ends']+r['example']['after_far_ends'],
                         r['internal_native'],r['native_count']),reverse=True)
        if candidates:
            r=candidates[0]
            print(r['source'],r['edges'],r['native_count'],r['example']['source_lengths'],r['example']['target_lengths'])
            (HERE/f'q{n}-candidate.json').write_text(json.dumps(r,indent=1)+'\n')
