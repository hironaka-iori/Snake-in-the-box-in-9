"""Find every archived shape within eight omitted vertices of the 191-9 witness, up to isometry."""
from collections import defaultdict, Counter
from itertools import permutations
from math import ceil
import json
from search import HERE, inputs


def runs(path, edges):
    axes=[(a^b).bit_length()-1 for a,b in zip(path,path[1:])]
    for i in range(len(path)-edges):
        word=axes[i:i+edges]
        labels=list(dict.fromkeys(word))
        yield tuple(labels.index(x) for x in word),tuple(labels),path[i]


def main():
    seeds=json.loads(next(HERE.parent.parent.glob("290-*/seeds.json")).read_bytes())
    focus=seeds["9"]["path"]
    threshold=8
    run_edges=ceil((len(focus)-threshold)/(threshold+1))-1
    index=defaultdict(list)
    for path in (focus,focus[::-1]):
        for key,labels,first in runs(path,run_edges):
            index[key].append((labels,first))
    active=set(focus)
    result={}
    for tag,dim,path in inputs():
        if not tag.startswith("191-"):
            continue
        images=set()
        for key,source,start in runs(path,run_edges):
            for target,end in index.get(key,[]):
                remaining=[j for j in range(9) if j not in source]
                for dest in permutations(j for j in range(9) if j not in target):
                    perm=dict(zip(source,target))
                    perm.update(zip(remaining,dest))
                    p=tuple(perm[i] for i in range(9))
                    mask=end ^ sum(1<<p[j] for j in range(9) if start&(1<<j))
                    images.add((p,mask))
        best=None
        for p,mask in sorted(images):
            v=mask ^ sum(1<<p[j] for j in range(9) if path[0]&(1<<j))
            outside=int(v not in active)
            for a,b in zip(path,path[1:]):
                v^=1<<p[(a^b).bit_length()-1]
                outside+=int(v not in active)
                if outside>threshold or (best and outside>=best["distance"]):
                    break
            else:
                best=dict(distance=outside,axis_images=p,translation=mask)
                if outside==0:
                    break
        if best:
            p,mask=best["axis_images"],best["translation"]
            image={mask ^ sum(1<<p[j] for j in range(9) if v&(1<<j)) for v in path}
            assert len(image)==len(path) and len(active-image)==best["distance"]
        result[tag]=best
    assert len(result)==131
    counts=Counter(str(r["distance"]) if r else "above_8" for r in result.values())
    out=dict(max_omissions=threshold,common_run_edges=run_edges,counts=counts,donors=result)
    (HERE/"transfer.json").write_text(json.dumps(out,separators=(",",":"))+"\n",encoding="ascii")
    print(dict(counts))


if __name__=="__main__":
    main()
