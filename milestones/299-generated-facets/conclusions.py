"""Reconcile the exhaustive source intervals, catalogue geometry and two independent join counts."""
from hashlib import sha256
from recombine import HERE,PREV,read,save


def main():
    intervals=[]
    start=0
    totals=[0]*5
    for p in sorted(HERE.glob("joins-189-*.json"),key=lambda f:int(f.name.split("-")[2])):
        r=read(p)
        if not r["complete"]:continue
        assert r["start"]==start and r["counts"][-1][0]==1
        start=r["end"]
        intervals.append(dict(file=p.name,start=r["start"],end=start,sha256=sha256(p.read_bytes()).hexdigest()))
        totals=[a+b for a,b in zip(totals,r["counts"][-1][1:])]
    assert start==8278
    parents=read(HERE/"audit/parents-189.json")
    assert parents["complete_primary_comparison"] and totals[2:]==[parents["summary"][k] for k in ("matched_footprints","exact_contacts","solutions")]
    old=read(PREV.parent/"join_audit/extended-census-190-0-8278.json")
    assert parents["exact_189_placements"]==totals[-1]-old["summary"]["solutions"]
    geometry=read(HERE/"audit/catalogue.json")
    added_hash=sha256((HERE/"new.json").read_bytes()).hexdigest()
    assert added_hash==geometry["new_sha256"]
    direct=read(HERE/"joins-192-0-12918-0.json")
    replay=read(HERE/"audit/census-192.json")
    assert added_hash==direct["input_sha256"]["new.json"]==replay["sha256"]["new"]
    assert direct["complete"] and not direct["paths"]
    assert direct["counts"][-1][3:]==[replay["new_pair_counts"][k] for k in ("matched_footprints","exact_contacts","solutions")]
    ar,br=[read(next((HERE/"return").glob("*-190-"+s+".json"))) for s in ("primary","independent")]
    assert all(r["complete"] and r["generated_sha256"]==added_hash for r in [ar,br])
    assert all(ar[k]==br[k] for k in ("matched_footprints","exact_contacts","solutions")) and ar["solutions"]==0
    ext=read(HERE/"extensions.json")
    assert parents["exact_189_classes"]==ext["parents"]==read(HERE/"sample.json")["distinct_parents"]
    result=dict(complete_intervals=intervals,old_threshold_189=dict(aligned=totals[2],exact=totals[3],connected=totals[4]),
        exact_189_placements=parents["exact_189_placements"],exact_189_shapes=parents["exact_189_classes"],
        new_facet_shapes=geometry["new_classes"],catalogue_sha256=added_hash,
        add_at_190={k:ar[k] for k in ("matched_footprints","exact_contacts","solutions")},
        add_at_192={k:replay["new_pair_counts"][k] for k in ("matched_footprints","exact_contacts","solutions")},
        greatest_containing_length_by_parent_count=ext["maximum_through_192"])
    generations=[dict(generation=1,inputs=8278,new_paths=parents["exact_189_classes"],new_facets=geometry["new_classes"])]
    second=read(HERE/"g2-joins-189-0-12918-100000.json")
    more=read(HERE/"generation2-counts.json")
    all_counts=totals[2:]
    assert second["complete"] and len(second["paths"])==more["parents"]
    generations.append(dict(generation=2,inputs=12918,new_paths=more["parents"],new_facets=more["extra_facets"]))
    all_counts=[a+b for a,b in zip(all_counts,second["counts"][-1][3:])]
    for level in range(3,8):
        r=read(HERE/"generations"/f"level-{level}.json")
        assert r["complete"] and set(r["extra_path_counts"])<={"189"}
        assert r["inputs"]==generations[-1]["inputs"]+generations[-1]["new_facets"]
        generations.append(dict(generation=level,inputs=r["inputs"],new_paths=len(r["paths"]),new_facets=len(r["facets"])))
        all_counts=[a+b for a,b in zip(all_counts,r["counts"][-1][3:])]
    assert generations[-1]["new_facets"]==0
    result.update(generations=generations,closure_facet_shapes=generations[-1]["inputs"],
                  closure_snake_shapes=1173+sum(r["new_paths"] for r in generations),
                  final_census=dict(zip(("matched_footprints","exact_contacts","solutions"),all_counts)))
    independent=HERE/"audit/closure-census-7.json"
    if independent.exists():
        r=read(independent)
        assert all(r["summary"][k]==n for k,n in result["final_census"].items())
        assert len(r["witnesses"])==result["closure_snake_shapes"]
        result["full_independent_census_sha256"]=sha256(independent.read_bytes()).hexdigest()
    save(HERE/"conclusions.json",result)
    print(result["old_threshold_189"],result["exact_189_shapes"],result["new_facet_shapes"])


if __name__=="__main__":
    main()
