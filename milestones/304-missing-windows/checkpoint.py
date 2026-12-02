"""Compare the recorded thresholds, explicit controls and independent mathematical decisions."""
from pathlib import Path
import json


HERE=Path(__file__).resolve().parent


def load(p):return json.loads(p.read_bytes())


def main():
    rounds=HERE.parent
    small=load(rounds/"302-local-arm-words/q9-k14.json")
    independent=load(rounds/"303-regrowing-local-arms/audit/k15-middle150-0-875.json")
    assert small["complete"] and small["archived_recovered"]==131 and independent["full"]
    assert independent["directed_cores"]==752188 and independent["archive_191"]==131
    bounds={};files={};comparisons=[]
    for f in sorted(HERE.glob("q9-k*-from*.json")):
        r=load(f);assert r["dimension"]==9
        full=r["complete"] and r["stop"]-r["start"]==r["roots"]
        if full and r["hit_cost"]<0 and r["archived_donor_paths"]==131:
            assert all(row["edges"]<191 for row in r["new_paths"])
            if r["maximum_missing"]+1>bounds.get(r["k"],0):
                bounds[r["k"]]=r["maximum_missing"]+1;files[r["k"]]=f.name
        comparisons.append(dict(file=f.name,exhaustive=full,complete_roots=r["complete_roots"],
                                roots=r["roots"],visits=r["visited"]))
    bridge={}
    for width in (1,2):
        r=load(HERE/f"three/records-{width}.json")
        assert r["all_splits_processed"] and not r["positive_cuts"]
        bridge[width]=r["total_pairs"]
    recovered=load(HERE/"recovered-190.json")
    assert recovered["parents"]==470 and recovered["reached"]=={"191":131,"192":0}
    q=load(HERE/"three/q8-98-construction.json")["vertices"]
    assert len(set(q))==len(q)==99
    # Any known shorter word gives a lower bound for all larger windows.
    # The 150-edge obstruction bounds each surviving run in the full path.
    positional={m:max(min(43,m-14),*(min(43,b+m-k) for k,b in bounds.items() if k<=m))
                if m>=min(bounds) else min(43,m-14) for m in range(15,151)}
    checkpoint=dict(rounds=[300,301,302,303,304],q9_longest_verified=191,reviewed_global_upper_bound=230,
                    independent_full_upper_bound_rebuild="pending",
                    missing_position_lower_bounds=bounds,evidence=files,
                    first_length_for_43_missing_positions=min(m for m,v in positional.items() if v>=43),
                    arbitrary_cut_bridge_pairs=bridge,minimum_uncovered_interior_edges=3,
                    unrestricted_middle_length=150,unrestricted_tail_replay=independent["full"],
                    q8_constructed_edges=len(q)-1,window_censuses=comparisons)
    (HERE/"checkpoint.json").write_text(json.dumps(checkpoint,indent=2)+"\n")
    print(bounds,checkpoint["first_length_for_43_missing_positions"],bridge,flush=True)


if __name__=="__main__":main()
