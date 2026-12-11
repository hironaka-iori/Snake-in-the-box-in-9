"""Find changes of crossing sites that preserve three native intervals in Q8."""
from collections import defaultdict
from itertools import combinations, groupby, permutations
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]


def steps(p):
    return [a ^ b for a,b in zip(p,p[1:])]


def sig(s):
    renamed = {}
    return bytes(renamed.setdefault(x, len(renamed)) for x in s)


def facets(p, ax):
    return [list(g) for _,g in groupby(p, lambda v: bool(v & ax))]


def anchors(path, width):
    for k in range(8):
        ax = 1 << k
        runs = facets(path, ax)
        for i, part in enumerate(runs):
            other = [j for j in range(1, len(runs)-1) if j != i and j%2 == i%2]
            if len(other) < 2:
                continue
            for offset in range(len(part)-width):
                p = part[offset:offset+width+1]
                yield sig(steps(p)), (p, ax)


def placements(p, target_index, width):
    """All facet-preserving maps that match some directed anchor of the stated width."""
    seen = set()
    axes = {1 << k for k in range(8)}
    for shape, (initial, ax) in anchors(p, width):
        for end, bx in target_index.get(shape, []):
            paired = dict(zip([ax] + steps(initial), [bx] + steps(end)))
            missing = sorted(axes-paired.keys())
            for rest in permutations(sorted(axes-set(paired.values()))):
                change = dict(paired)
                change.update(zip(missing, rest))
                perm = tuple(change[1 << k] for k in range(8))
                def mapped(v):
                    return sum(b for k,b in enumerate(perm) if v >> k & 1)
                t = mapped(initial[0]) ^ end[0]
                code = (perm, t, bx)
                if code not in seen:
                    seen.add(code)
                    yield perm, t, ax, bx, [mapped(v)^t for v in p]


def common(r,s):
    shared = set(s)
    pieces = [list(g) for take,g in groupby(r, shared.__contains__) if take]
    return max(pieces, key=len, default=[])


def ports(path, axis, side):
    return {a if bool(a & axis) == side else b
            for a,b in zip(path,path[1:]) if a^b == axis}


def compare(old, new, axis, minimum):
    a, b = facets(old, axis), facets(new, axis)
    for side in (False, True):
        left = [i for i,r in enumerate(a) if bool(r[0] & axis) == side]
        right = [j for j,r in enumerate(b) if bool(r[0] & axis) == side]
        oldports, newports = ports(old,axis,side), ports(new,axis,side)
        lost, gained = oldports-newports, newports-oldports
        if not lost and not gained:
            continue
        overlaps = []
        for i in left:
            for j in right:
                retained = common(a[i],b[j])
                if len(retained) >= 3:
                    overlaps.append((i,j,retained))
        for i,j,arm in overlaps:
            if len(arm)-1 < minimum:
                continue
            tails = [(h,k,r) for h,k,r in overlaps if h!=i and k!=j and
                     0<h<len(a)-1 and 0<k<len(b)-1]
            for x,y in combinations(tails,2):
                if x[0]==y[0] or x[1]==y[1]:
                    continue
                altered = sum(len(({a[h][0],a[h][-1]} ^ {b[k][0],b[k][-1]}))
                              for h,k,r in (x,y))
                if not altered:
                    continue
                native_old = {v for h in left for v in a[h]}
                native_new = {v for k in right for v in b[k]}
                yield dict(axis=axis.bit_length()-1,side=int(side),
                    old_run_edges=[len(r)-1 for r in a],new_run_edges=[len(r)-1 for r in b],
                    old_native_components=len(left),new_native_components=len(right),
                    retained=[dict(old=h,new=k,vertices=r) for h,k,r in [(i,j,arm),x,y]],
                    lost_ports=sorted(lost),gained_ports=sorted(gained),
                    lost_native=sorted(native_old-native_new),gained_native=sorted(native_new-native_old))


def main():
    catalogue=json.loads((M/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    target=next(r['path'] for r in catalogue if r['donor_index']==20)
    width=11
    idx=defaultdict(list)
    for orient in (target,target[::-1]):
        for k,mark in anchors(orient,width):
            idx[k].append(mark)
    selected={}
    examined={}
    for row in catalogue:
        if row['edges'] not in (96,97):
            continue
        d,p=row['donor_index'],row['path']
        seen=0
        for perm,t,source_axis,target_axis,before in placements(p,idx,width):
            seen+=1
            omitted=set(before)-set(target)
            if not omitted:
                continue
            for trial in compare(before,target,target_axis,width):
                arm,x,y=[len(r['vertices'])-1 for r in trial['retained']]
                ne=len(trial['lost_native'])+len(trial['gained_native'])
                score=(arm,min(x,y),x+y,-ne,-len(omitted))
                few=(-ne,arm,min(x,y),x+y,-len(omitted))
                choices=[(f'donor-{d}',score),('longest',score),('fewest-native-edits',few)]
                if trial['old_native_components']==trial['new_native_components']==3:
                    choices.append(('exactly-three-native',score))
                if len(omitted)>=10:
                    choices.append(('distant',score))
                for name,rank in choices:
                    if name not in selected or rank>tuple(selected[name]['rank']):
                        selected[name]=dict(donor=d,rank=list(rank),source_axis=source_axis.bit_length()-1,
                            axis_images=[b.bit_length()-1 for b in perm],translation=t,
                            omitted=sorted(omitted),added=sorted(set(target)-set(before)),
                            before=before,after=target,**trial)
        examined[d]=seen
    for name,row in selected.items():
        print(name,row['donor'],row['rank'],row['lost_ports'],row['gained_ports'],flush=True)
    (HERE/'constructions.json').write_text(json.dumps(dict(minimum_main=width,examined=examined,
        constructions=selected),separators=(',',':'))+'\n',encoding='ascii')


if __name__=='__main__':
    main()
