"""Reconcile the per-cut high-path counts with the known constructions."""
from pathlib import Path
from assemble import HERE,M,read,save,shape,verify


def main():
    results={}
    for f in sorted(HERE.glob("*-terminal-*.json")):
        r=read(f);cuts=r["cuts"];record=r["target"]-2
        summary=dict(cuts=len(cuts),all_complete=all(c["complete"] for c in cuts),
                     left_lengths=[c["terminal_length"] for c in cuts],
                     totals={k:sum(c[k] for c in cuts) for k in
                             ("pairs","shell_pass","candidates","partial_permutations","placements",
                              "expanded","cache_resets","free_visits")})
        if r["group"]=="all":
            assert all(c["known"]=={"190":1042,"191":131,"192":0} for c in cuts)
            summary["nonarchive_by_length"]={i:sum(c["other"][str(i)] for c in cuts) for i in range(record,r["target"]+1)}
            summary["all_donors_recovered_each_cut"]=True
        else:
            ref=read(M/"276-partners-of-optimal-arms/input-arms.json")["published"]["Carlson"]["geometric_vertices"]
            paths=[e["vertices"] for c in cuts for e in c["examples"] if e["edges"]==98]
            assert paths and all(shape(q)==shape(ref) for q in paths)
            for q in paths:verify(q,8)
            summary["carlson_recovered"]=True
        results[f.name]=summary
    save(HERE/"conclusions.json",results)
    for f,s in results.items():print(f,s["cuts"],s["totals"]["pairs"],s.get("nonarchive_by_length"))


if __name__=="__main__":main()
