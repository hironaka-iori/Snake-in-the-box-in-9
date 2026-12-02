"""Find the exact length of the longest local windows inherited by optimal eight-cube paths."""
from collections import defaultdict
from itertools import combinations
import argparse
import json
from enumerate import HERE,bank,coordinates,normal,save,shape,verify


def pool(paths,k):
    masks=defaultdict(int);sources={}
    for i,path in enumerate(paths):
        moves=coordinates(path)
        for j in range(len(moves)-k+1):
            seq=moves[j:j+k]
            for rev,w in enumerate((seq,seq[::-1])):
                key=normal(w)
                masks[key]|=1<<i
                sources.setdefault(key,[i,j,rev])
    return masks,sources


def covers(masks,n):
    for size in range(1,n+1):
        hits=[]
        for group in combinations(range(n),size):
            select=sum(1<<i for i in group)
            if all(select&mask for mask in masks):hits.append(group)
        if hits:return hits
    raise ValueError("One target window is missing")


def main(group):
    donors,source=bank(8,group)
    selected={shape(coordinates(q)) for q in donors}
    ids=[r["donor_index"] for r in json.loads(source.read_bytes())["rows"] if r["edges"]==96 and shape(coordinates(r["path"])) in selected]
    published=HERE.parent/"276-partners-of-optimal-arms/input-arms.json"
    rows=json.loads(published.read_bytes())["published"]
    targets={name:row.get("geometric_vertices",row.get("path")) for name,row in rows.items() if isinstance(row,dict)}
    out={}
    for name,path in targets.items():
        verify(path,8);steps=coordinates(path);assert len(steps)==98
        thresholds=[0]*len(donors);last={}
        for k in range(1,98):
            masks,lookup=pool(donors,k)
            all_windows=[normal(steps[j:j+k]) for j in range(len(steps)-k+1)]
            missing=[(j,w) for j,w in enumerate(all_windows) if w not in masks]
            if missing:
                last.update(first_failure=k,missing=missing)
                break
            for i in range(len(donors)):
                if all(masks[w]>>i&1 for w in all_windows):thresholds[i]=k
            last=dict(complete_through=k,number_positions=len(all_windows),word_map=[lookup[w] for w in all_windows],
                      target_distinct_words=len(set(all_windows)))
        k=last["complete_through"];masks,_=pool(donors,k)
        hits=covers({masks[normal(steps[j:j+k])] for j in range(99-k)},len(donors))
        last.update(minimum_donors=len(hits[0]),minimum_covers=hits,individual_thresholds=thresholds,
                    canonical_word=shape(steps),path=path,url=rows[name]["url"])
        out[name]=last
        print(name,k,"first missing",len(last["missing"]),"minimum donors",len(hits[0]),"single",thresholds,flush=True)
    dest="q8-comparison.json" if group=="all" else "q8-comparison-outside.json"
    save(HERE/dest,dict(donor_indices=ids,targets=out))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--group",choices=["all","outside"],default="all")
    main(p.parse_args().group)
