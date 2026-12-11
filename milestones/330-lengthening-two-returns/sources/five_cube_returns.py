"""Enumerate optimal Q5 returns, their archive occurrences and their available placements."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import gzip
import json
import runpy

from short_return_donors import M, OLD, HERE, read, mask, steps, word


def class_key(path):
    w=steps(path)
    return "".join(map(str,min(word(w),word(w[::-1]))))


def five_cube_paths():
    adj = [{v^(1<<i) for i in range(5)} for v in range(32)]
    sources = {}
    max_edges = 0
    def extend(p,occupied):
        nonlocal max_edges
        max_edges = max(max_edges,len(p)-1)
        if len(p)==14:
            key=class_key(p)
            for offset in range(32):
                q=tuple(v^offset for v in p)
                sources[mask(q)]=(key,min(q,q[::-1]))
        for w in sorted(adj[p[-1]]-occupied):
            if adj[w]&occupied=={p[-1]}:
                extend(p+[w],occupied|{w})
    extend([0],{0})
    assert max_edges==13 and len(sources)==15360
    return sources


def occurrences(paths):
    counts=Counter()
    shapes=defaultdict(set)
    for i,p in enumerate(paths):
        w=steps(p)
        for j in range(1,len(w)-13):
            inside=w[j:j+13]
            if len(set(inside))==5 and w[j-1]==w[j+13] and w[j-1] not in inside:
                k=class_key(p[j:j+14])
                counts[k]+=1
                shapes[k].add(i)
    return {k:dict(count=n,archive_members=len(shapes[k])) for k,n in counts.items()}


def placements(sources):
    data=json.loads(gzip.decompress((OLD/"geometry/iterations/records-any.json.gz").read_bytes()))
    replay=runpy.run_path(str(OLD/"geometry/iterations/replay.py"))
    long_returns={}
    for i,(long,_) in enumerate(replay["stored_masks"](data)):
        if long not in long_returns:
            long_returns[long]=(i,replay["path_order"](long),mask(long))
    marked=read(OLD/"short-return-73.json")["fixed_runs"]
    fixed=set(marked["0"]+marked["6"])
    available=set(range(256))-fixed-{v^(1<<j) for v in fixed for j in range(8)}
    counts=Counter()
    minimum={}
    longest={}
    original_face={}
    for axes in combinations(range(8),5):
        other=sorted(set(range(8))-set(axes))
        for side in range(8):
            base=sum(((side>>j)&1)<<a for j,a in enumerate(other))
            cube=[base+sum(((v>>j)&1)<<a for j,a in enumerate(axes)) for v in range(32)]
            free=mask(i for i,w in enumerate(cube) if w in available)
            original=(tuple(axes)==(0,1,2,3,4) and base==160)
            if free.bit_count()<14 and not original:
                continue
            for bits,(key,seq) in sources.items():
                if bits&~free and not original:
                    continue
                path=[cube[v] for v in seq]
                avoid=set(path)|{v^(1<<j) for v in path for j in range(8)}
                if original:
                    removed=sorted(fixed&avoid)
                    if key not in original_face or len(removed)<original_face[key]["number_blocked"]:
                        original_face[key]=dict(number_blocked=len(removed),blocked_fixed_sites=removed,path=path)
                if bits&~free:
                    continue
                counts[key]+=1
                conflict_mask=mask(avoid)
                for long,(i,ordered,occupied) in long_returns.items():
                    n=(occupied&conflict_mask).bit_count()
                    if key not in minimum or n<minimum[key]["number_blocked"]:
                        minimum[key]=dict(number_blocked=n,blocked_long_sites=sorted(long&avoid),
                                          long_representative=i,short_path=path)
                    segments=[]
                    section=[]
                    for v in ordered:
                        if v in avoid:
                            if section:segments.append(section)
                            section=[]
                        else:
                            section.append(v)
                    if section:segments.append(section)
                    segment=max(segments,key=len,default=[])
                    if key not in longest or len(segment)>len(longest[key]["long_interval"]):
                        longest[key]=dict(long_representative=i,long_interval=segment,short_path=path)
    return dict(available_native_sites=len(available),compatible_placements=dict(counts),
                minimum_blocked_original_long_sites=minimum,longest_preservable_long_intervals=longest,
                original_five_face_minimum_blocked_main_or_terminal=original_face)


if __name__=="__main__":
    sources=five_cube_paths()
    donors=runpy.run_path(str(M/"309-rebuilding-the-missing-face/transplant/scan.py"))["donors"]
    out=dict(dimension_five_maximum_edges=13,
             labelled_paths_by_shape=dict(Counter(k for k,_ in sources.values())),
             records=occurrences(donors("records")[1]),near190=occurrences(donors("near190")[1]),
             all_coordinate_five_faces=placements(sources))
    (HERE/"five-cube-returns.json").write_text(json.dumps(out,separators=(",",":"))+"\n",encoding="ascii",newline="\n")
    print(out["labelled_paths_by_shape"],out["records"],out["near190"])
    r=out["all_coordinate_five_faces"]
    print(r["compatible_placements"],{k:v["number_blocked"] for k,v in r["minimum_blocked_original_long_sites"].items()},
          {k:len(v["long_interval"])-1 for k,v in r["longest_preservable_long_intervals"].items()})
