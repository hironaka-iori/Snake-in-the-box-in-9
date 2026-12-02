"""Reconcile all terminal splits with the 167-edge projection exclusion."""
from collections import Counter
import json
import runpy
from splice import HERE,M,bank,shape,save

def main():
    prior=M/"307-escaping-the-projection-family/threshold"
    loader=runpy.run_path(str(prior/"search.py"))
    old,_=loader["initial"]()
    read=loader["read"];closure=read(prior/"167/closure.json")
    class189={shape(p) for p in old}
    for row in closure["new189"]:
        block=read(prior/"167"/row["file"])
        target=block["added"][row["row"]]["vertices"]
        class189.add(shape(target[row["trim"]:row["trim"]+190]))
    _,_,all_donors,_=bank("all")
    donors={k:v for k,v in all_donors.items() if k.startswith("191:")}
    created=read(prior/"167/construction.json")["target_paths"]
    donors.update({f"exit:{i}":q for i,q in enumerate(created)})
    windows={shape(q[k:k+190]) for q in donors.values() for k in range(len(q)-189)}
    assert closure["closed"] and closure["searched"]==len(class189)==3754 and not closure["found192"]
    assert len(donors)==133 and windows<=class189
    counts=Counter();covered={};reached=set();rows=[]
    for cut in [26,35,44,53,62,71,80,88]:
        f=HERE/f"records-rim-all-{cut}-{184-cut}-blocks.json"
        if not f.exists():continue
        r=read(f);stats=r["counts"]
        assert r["bank"]==list(donors) and r["arbitrary_translated_blocks"]
        assert r["complete"] and r["base"]==184 and r["cut"]==cut
        assert stats["pairs"]==stats["left_shapes"]*stats["right_shapes"]
        assert r["known"][1]==131 and r["other"][-1]==0
        for k in ("pairs","placements","expanded","free_visits"):counts[k]+=stats[k]
        reached.update(r["archive_ids_reached"])
        for shorter in range(cut,min(97,cut+9)):covered[shorter]=cut
        rows.append(dict(cut=cut,range=[cut,min(96,cut+8)],counts=stats,known=r["known"],other=r["other"]))
    missing=sorted(set(range(26,97))-covered.keys())
    save(HERE/"coverage.json",dict(donors=len(donors),donor_189_windows=len(windows),
        verified_189_source_family=len(class189),maximum_per_arm_in_a_192=166,
        short_excluded_by_projection=list(range(26)),short_covered_by_joins=covered,
        missing_short_lengths=missing,all_covered=not missing,totals=counts,cuts=rows,
        reached_archive_counts=dict(Counter(k.split(":")[0] for k in reached))))
    print("Covered",len(covered),"of 71 remaining shorter lengths; missing",missing,"; totals",counts,flush=True)

if __name__=="__main__":main()
