"""Find long archived paths in the 50 labelled native families under cube isometry."""
from collections import defaultdict
from itertools import groupby
from pathlib import Path
import json
import runpy
from classes import HERE,M,ROUND,canon,cases,components,read,transform

previous=runpy.run_path(str(M/'327-releasing-a-tip-for-two-returns/nearby/scan.py'))


def profile(parts):
    return tuple(sorted(map(len,parts)))


def delete_axis(v,a):
    return (v&((1<<a)-1))|((v>>(a+1))<<a)


def main():
    labels=cases()
    targets=defaultdict(list)
    sizes=set()
    for name,(sites,ports) in labels.items():
        key,frames=canon(sites,set())
        targets[key[0]].append((name,sites,ports,frames))
        sizes.add(profile(components(sites)))
    winners={}
    hits=defaultdict(lambda:defaultdict(set))
    cache={}
    counts={}
    for group in ('records','near190','pool189','additional189'):
        bank=previous['more_paths']() if group=='additional189' else previous['donors'](group)[1]
        count=0
        for row,path in enumerate(bank):
            count+=1
            for axis in range(9):
                runs=[list(g) for _,g in groupby(path,lambda v:(v>>axis)&1)]
                for h in (0,1):
                    native=runs[h::2]
                    if profile(native) not in sizes:
                        continue
                    side=(native[0][0]>>axis)&1
                    sites=frozenset(delete_axis(v,axis) for sub in native for v in sub)
                    if sites not in cache:
                        key,frames=canon(sites,set())
                        cache[sites]=(key[0],frames)
                    k,frames=cache[sites]
                    if k not in targets:
                        continue
                    far={delete_axis(v,axis) for v in path if (v>>axis)&1!=side}
                    perm,t=frames[0]
                    F={transform(v,perm,t) for v in far}
                    for name,occ,ports,to in targets[k]:
                        for pm,tr in to:
                            if any(transform(v,pm,tr) not in F for v in ports):
                                continue
                            hits[name][group].add(row)
                            if name in winners:
                                break
                            back={transform(v,pm,tr):v for v in range(256)}
                            q=[back[transform(delete_axis(v,axis),perm,t)] +
                               (256 if ((v>>axis)&1)!=side else 0) for v in path]
                            assert {v for v in q if v<256}==occ and set(v+256 for v in ports)<=set(q)
                            assert len(set(q))==len(q) and all(0<=v<512 for v in q)
                            assert all(((q[i]^q[j]).bit_count()==1)==(j==i+1)
                                       for i in range(len(q)) for j in range(i+1,len(q)))
                            winners[name]=dict(edges=len(q)-1,group=group,source_index=row,
                                               source_axis=axis,source_native_side=side,vertices=q)
                            break
        counts[group]=count
    out=dict(archive_counts=counts,distinct_labelled_native_sets_in_matching_size_profiles=len(cache),
             hits={k:{g:sorted(s) for g,s in v.items()} for k,v in hits.items()},witnesses=winners)
    (HERE/'archive-matches.json').write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='ascii')
    print(counts,len(cache),{n:v['edges'] for n,v in winners.items()})


if __name__=='__main__':
    main()
