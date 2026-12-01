"""Exhibit an outside-catalogue facet using its invariant Hamming distances."""
import argparse,json
from collections import Counter
from run import HERE,valid


def fingerprint(points):
    counts=[0]*9
    for i,u in enumerate(points):
        for j in range(i):counts[(u^points[j]).bit_count()]+=1
    return (len(points),*counts[1:])


def main(limit):
    source=json.loads((HERE/f"extended-189-harvest{limit}.json").read_bytes())
    forest=json.loads((HERE/"extended.json").read_bytes())
    hist={fingerprint(r["points"]) for r in forest}
    assert len(forest)==8278
    result=None
    for j,r in enumerate(source.get("distinct_snakes",[])):
        q=r["path"];valid(q,9)
        if len(q)!=190:continue
        left=forest[r["first"]]["points"];right=forest[r["second"]]["points"]
        moved={r["shift"]^sum(((v>>i)&1)<<b for i,b in enumerate(r["axes"])) for v in left}
        assert sorted(r["axes"])==list(range(8)) and set(q)==moved|{256+v for v in right}
        examples=[]
        for a in range(9):
            for s in (0,1):
                inside=sorted((v&((1<<a)-1))|((v>>(a+1))<<a) for v in q if v>>a&1==s)
                key=fingerprint(inside)
                if key not in hist:examples.append(dict(axis=a,side=s,occupancy=len(inside),pair_distance_counts=key[1:]))
        if examples and (result is None or len(examples)>len(result["new_facets"])):
            result=dict(sample_index=j,length=189,path=q,first_class=r["first"],second_class=r["second"],
                first_origin=forest[r["first"]]["sources"][0],second_origin=forest[r["second"]]["sources"][0],
                first_axes=r["axes"],first_shift=r["shift"],new_facets=examples)
    report=dict(archive_classes=len(forest),distinct_archive_fingerprints=len(hist),witness=result)
    (HERE/"descent-witness.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    print("witness",result is not None, "outside facets certified",0 if result is None else len(result["new_facets"]))


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--limit",type=int,default=64);main(a.parse_args().limit)
