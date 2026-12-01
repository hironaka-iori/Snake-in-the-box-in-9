"""Classify all 189-edge parents by containment in an archived snake and by free endpoint growth."""
import csv
import io
import argparse
from collections import Counter
from zipfile import ZipFile

from recombine import HERE,PREV,read,save,valid,word


def shape(q):
    return min(word(q), word(q[::-1]))


def parent_paths():
    parents={}
    earlier=PREV/"extended-189-harvest64.json"
    for i,r in enumerate(read(earlier)["distinct_snakes"]):
        parents[shape(r["path"])]=(earlier.name,i,r["path"])
    for f in sorted(HERE.glob("joins-189-*.json")):
        for i,r in enumerate(read(f)["paths"]):
            parents.setdefault(shape(r["path"]),(f.name,i,r["path"]))
    return parents


def main(closure):
    root=HERE.parents[1]
    with ZipFile(root/"work/record_snakes.csv.zip") as z:
        records=csv.DictReader(io.StringIO(z.read("snakes_dim9_190.csv").decode()))
        archive=[list(map(int,r["vertices"].split())) for r in records]
    archive.extend(r["vertex_sequence"] for r in read(root/"work/bank9.json"))
    archived={shape(q) for q in archive}
    windows={shape(q[i:i+190]) for q in archive for i in range(len(q)-189)}
    neighbours=[{v^(1<<i) for i in range(9)} for v in range(512)]
    parents=parent_paths()
    assert len(parents)==read(HERE/"sample.json")["distinct_parents"]
    if closure:
        ledgers=[HERE/"g2-joins-189-0-12918-100000.json",*sorted((HERE/"generations").glob("level-*.json"))]
        for f in ledgers:
            for i,r in enumerate(read(f)["paths"]):
                assert len(r["path"])==190
                parents.setdefault(shape(r["path"]),(f.relative_to(HERE).as_posix(),i,r["path"]))
        assert len(parents)==2616
    longest=Counter()
    seen=[set() for _ in range(3)]
    fresh=[{} for _ in range(3)]
    examples=[]
    for key,(filename,index,q) in parents.items():
        paths=[q]
        top=189
        for depth in range(3):
            next_paths={}
            for p in paths:
                sites=set(p)
                for reverse in (False,True):
                    ray=p[::-1] if reverse else p
                    tip=ray[-1]
                    for v in neighbours[tip]-sites:
                        if neighbours[v]&sites!={tip}:continue
                        extended=ray+[v]
                        k=shape(extended)
                        next_paths[k]=extended
                        if k not in seen[depth]:
                            seen[depth].add(k)
                            valid(extended,9)
                            if k not in archived:
                                fresh[depth][k]=dict(path=extended,source=[filename,index])
            if not next_paths:break
            paths=list(next_paths.values())
            top+=1
        longest[top]+=1
        if key not in windows and len(examples)<5:
            examples.append(dict(source=[filename,index],maximum_through_192=top))
    dest="closure-extensions.json" if closure else "extensions.json"
    save(HERE/dest,dict(parents=len(parents),archived_windows=len(windows),
         parents_inside_archive=len(parents.keys()&windows),parents_outside_archive=len(parents.keys()-windows),
         maximum_through_192=dict(longest),distinct_at_190_191_192=[len(s) for s in seen],
         unarchived_at_190_191_192=[list(s.values()) for s in fresh],outside_examples=examples))
    print(len(parents),len(parents.keys()&windows),longest,[len(s) for s in seen],[len(s) for s in fresh])


if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("--closure",action="store_true")
    main(parser.parse_args().closure)
