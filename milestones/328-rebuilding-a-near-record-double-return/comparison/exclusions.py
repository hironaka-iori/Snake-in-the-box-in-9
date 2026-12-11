"""Independently exclude one edge beyond each observed retained-arm maximum."""
from collections import defaultdict
from itertools import combinations, groupby, permutations
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]


def windows(path,n):
    for axis in range(8):
        runs=[list(g) for _,g in groupby(path,lambda v:(v>>axis)&1)]
        for h,r in enumerate(runs):
            returns=[q for j,q in enumerate(runs) if j!=h and j%2==h%2 and 0<j<len(runs)-1]
            if len(returns)<2:
                continue
            for i in range(len(r)-n):
                s=r[i:i+n+1]
                occurrences=defaultdict(int)
                for j,(a,b) in enumerate(zip(s,s[1:])):
                    occurrences[(a^b).bit_length()-1] |= 1<<j
                # Positions occupied by a transition label determine its image.
                yield tuple(sorted(occurrences.values())),(axis,s[0],occurrences,returns)


def resolve(old,new,n):
    target=defaultdict(list)
    for p in (new,new[::-1]):
        for pat,meta in windows(p,n):
            target[pat].append(meta)
    anchors=0
    eligible=0
    maps=set()
    for pat,(a,u,coords,left_returns) in windows(old,n):
        for b,v,dst,right_returns in target[pat]:
            anchors+=1
            inverse={value:k for k,value in dst.items()}
            fixed={k:inverse[z] for k,z in coords.items()}
            fixed[a]=b
            for extra in permutations(sorted(set(range(8))-set(fixed.values()))):
                d=fixed|dict(zip(sorted(set(range(8))-fixed.keys()),extra))
                def change(x):
                    return v^sum(1<<d[k] for k in range(8) if ((x^u)>>k)&1)
                maps.add((tuple(d[k] for k in range(8)),change(0),b))
                image={change(x) for x in old}
                universe=set(new)
                if image<=universe:
                    continue
                # Crossing sites are the selected native vertices whose copies are selected.
                side=(v>>b)&1
                sites=lambda S:{z for z in S if (z>>b)&1==side and z^(1<<b) in S}
                if sites(image)==sites(universe):
                    continue
                candidates=[]
                for i,r in enumerate(left_returns):
                    q=[change(x) for x in r]
                    triples={min(tuple(q[k:k+3]),tuple(q[k:k+3][::-1])) for k in range(len(q)-2)}
                    for j,t in enumerate(right_returns):
                        if any(min(tuple(t[k:k+3]),tuple(t[k:k+3][::-1])) in triples
                               for k in range(len(t)-2)):
                            candidates.append((i,j,{q[0],q[-1]}!={t[0],t[-1]}))
                if any(x[0]!=y[0] and x[1]!=y[1] and (x[2] or y[2]) for x,y in combinations(candidates,2)):
                    eligible+=1
    assert eligible==0
    return dict(first_excluded=n,ordered_window_pairs=anchors,distinct_maps_and_axes=len(maps),
                placements_meeting_all_marking_conditions=eligible)


def main():
    rows=json.loads((M/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    target=next(r['path'] for r in rows if r['donor_index']==20)
    witnessed=json.loads((HERE/'constructions.json').read_bytes())['constructions']
    report={}
    for r in rows:
        d=r['donor_index']
        if r['edges'] not in (96,97):
            continue
        length=len(witnessed[f'donor-{d}']['retained'][0]['vertices'])
        report[d]=resolve(r['path'],target,length)
    (HERE/'exclusions.json').write_text(json.dumps(report,indent=2)+'\n',encoding='ascii')
    print(sum(r['ordered_window_pairs'] for r in report.values()),'ordered matching windows')


if __name__=='__main__':
    main()
