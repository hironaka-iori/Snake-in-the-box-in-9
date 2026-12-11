"""Classify exact occupied native supports with prescribed crossing sites in Q8."""
from collections import defaultdict
from itertools import permutations
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
M=ROUND.parent
AXES={1<<i for i in range(8)}


def read(path):
    return json.loads(path.read_bytes())


def components(sites):
    remaining=set(sites)
    neighbours={v:{a^v for a in AXES}&remaining for v in remaining}
    assert max(map(len,neighbours.values()))<=2
    runs=[]
    for v in sorted(remaining):
        if v not in remaining or len(neighbours[v])>1:
            continue
        path=[]
        while v in remaining:
            remaining.remove(v)
            path.append(v)
            nxt=neighbours[v]&remaining
            if not nxt:
                break
            v,=nxt
        runs.append(path)
    assert not remaining
    return runs


def transform(v,perm,shift):
    return shift^sum(perm[i] for i in range(8) if (v>>i)&1)


def canon(sites,ports):
    """Fix an oriented longest component, complete the remaining axis order freely."""
    parts=components(sites)
    longest=max(map(len,parts))
    best=None
    attaining=[]
    for run in parts:
        if len(run)!=longest:
            continue
        for path in (run,run[::-1]):
            used=list(dict.fromkeys(v^w for v,w in zip(path,path[1:])))
            for tail in permutations(sorted(AXES-set(used))):
                ordering=used+list(tail)
                perm=tuple(1<<ordering.index(1<<j) for j in range(8))
                shift=transform(path[0],perm,0)
                image=lambda x:transform(x,perm,shift)
                key=(tuple(sorted(map(image,sites))),tuple(sorted(map(image,ports))))
                if best is None or key<best:
                    best,attaining=key,[]
                if key==best:
                    attaining.append((perm,shift))
    return best,attaining


def cases():
    result={}
    for label,r in read(ROUND/'geometry/catalogue.json').items():
        old={v for v in r['ordered_vertices'] if v<256}
        for i,m in enumerate(r['moves']):
            occupied=old-{m['removed']}|{m['added']}
            result[f'{label}/{i}']=(occupied,set(m['new_ports']))
    return result


def meetings(old,required,source):
    """Images of required sets inside source, anchored on one complete run."""
    p=max(components(old),key=len)
    pieces=components(source)
    fits=[]
    used=list(dict.fromkeys(x^y for x,y in zip(p,p[1:])))
    for run in pieces:
        for q in (run,run[::-1]):
            for i in range(len(q)-len(p)+1):
                w=q[i:i+len(p)]
                mapping={a^b:c^d for a,b,c,d in zip(p,p[1:],w,w[1:])}
                if len(set(mapping.values()))!=len(used):
                    continue
                for rest in permutations(sorted(AXES-set(mapping.values()))):
                    change=mapping|dict(zip(sorted(AXES-mapping.keys()),rest))
                    perm=tuple(change[1<<k] for k in range(8))
                    shift=transform(p[0],perm,0)^w[0]
                    image=lambda v:transform(v,perm,shift)
                    if list(map(image,p))==w and set(map(image,old))<=source:
                        fits.append(dict(axis_images=[a.bit_length()-1 for a in perm],translation=shift,
                                         required_ports=sorted(map(image,required))))
    return fits


def main():
    families=cases()
    old=M/'328-rebuilding-a-near-record-double-return'
    certificates={}
    for ledger in (old/'decisions-32810.json',old/'decisions-32816.json'):
        for r in read(ledger):
            assert r['status']=='excluded' and not r['pins']
            shape=set(r['required'])
            label=r.get('native_key','trim-first-short-return')
            certificates[label]=(set(v for v in shape if v<256),set(v-256 for v in shape if v>=256),
                                 set(r['banned']),r['minimum'])
    groups=defaultdict(list)
    nativegroups=defaultdict(list)
    maps={}
    for key,(occ,ports) in families.items():
        k,frames=canon(occ,ports)
        groups[k].append(key)
        nativegroups[k[0]].append(key)
        perm,t=frames[0]
        maps[key]=dict(axis_images=[v.bit_length()-1 for v in perm],translation=t)
    transfer={}
    for key,(occ,ports) in families.items():
        for label,(oldset,oldports,banned,minimum) in certificates.items():
            # The exact-occupancy certificates cover exactly their own native set.
            if banned and len(occ)!=len(oldset):
                continue
            for frame in meetings(oldset,oldports,occ):
                wanted=set(frame['required_ports'])
                transfer.setdefault(key,[]).append(dict(certificate=label,minimum=minimum,
                    extra_required_ports=sorted(wanted-ports),**frame))
    out=dict(labelled=len(families),native_classes=len(nativegroups),classes=len(groups),
             classes_by_family=list(groups.values()),native_only=list(nativegroups.values()),
             canonical_maps=maps,overlap_with_round_328=transfer)
    (HERE/'classes.json').write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='ascii')
    print(len(families),len(groups),len(nativegroups),[g for g in groups.values() if len(g)>1])
    print(transfer)


if __name__=='__main__':
    main()
