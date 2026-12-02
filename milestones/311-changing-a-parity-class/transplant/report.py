"""Reconcile the broad donor census and verify its largest connected intersection."""
from pathlib import Path
from collections import Counter
import sys
HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
P309=M/"309-rebuilding-the-missing-face/transplant"
P310=M/"310-recombining-missing-face-snakes/transplant"
sys.path.insert(0,str(P309))
from scan import donors,load,save
from witness import checked,canonical_frame

def main():
    pairs=[(P309/"near190-0-180-105.json",P309/"near-first-assembly.json"),
        (P310/"near190-180-480-107.json",P310/"near190-180-480-107-grow-220000.json"),
        (HERE/"near190-480-1042-95.json",HERE/"near190-480-1042-95-grow-220000.json")]
    summaries=[];witnesses=[];stats=[];n,bank=donors("near190")
    for s,g in pairs:
        d=load(s);r=load(g);summaries+=d["rows"];witnesses+=r["examples"]
        stats.append({k:r[k] for k in ("unique_cases","complete","capped","states","best")})
    assert sorted(x["source"] for x in summaries)==list(range(len(bank)))
    top=max(v["maximum"] for v in summaries);attained=[]
    for w in witnesses:
        t=w["source"];l,r=t["interval"]
        if r-l==top:attained.append(w)
    winner=max(attained,key=lambda w:w["edges"]);t=winner["source"];l,r=t["interval"];q=winner["vertices"]
    checked(q,n);frame,mp,delta,F=canonical_frame(q,t,n);arm=bank[t["source"]][l:r+1]
    assert any(arm==p[i:i+len(arm)] for p in (q,q[::-1]) for i in range(len(q)-len(arm)+1))
    save(HERE/"190-overlap.json",dict(sources=len(bank),maximum=top,upper_bound_forest_compatibility=top,
        attained_by_connected_path=True,matching_source_indices=[v["source"] for v in summaries if v["maximum"]==top],
        histogram=dict(Counter(v["maximum"] for v in summaries)),charts=sum(v["charts"] for v in summaries),
        sample_growth=stats,witness=dict(edges=len(q)-1,vertices=frame,face_sites=F,
        original_vertices=q,source=t,permutation=mp,translation=delta)))
    print(len(bank),top,len(q)-1,flush=True)
if __name__=="__main__":main()
