"""Derive every covered split from the saved exact joined-core results."""
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/"305-rebuilding-the-middle"/"construct"))
from assemble import read,save,verify,shape

def main():
    files=sorted(HERE.glob("all-*.json"))
    anchors=[]
    for f in files:
        report=read(f)
        assert report["donors"]==1173 and report["target"]==192
        for r in report["cuts"]:
            if not r["complete"]:continue
            assert r["left_shapes"]*r["right_shapes"]==r["pairs"]
            assert sum(r["other"].values())==0 and r["known"]=={"190":1042,"191":131,"192":0}
            for example in r["examples"]:verify(example["vertices"],9)
            anchors.append(dict(a=r["left"],b=r["right"],source=f.name,
                counts={k:r[k] for k in ("pairs","radial","coordinate","maps","placements","expanded","cache_resets","free_visits")}))
    profile=[]
    for length in range(160,193):
        nn=length-1;valid=[];certs={}
        for x in range(1,length//2+1):
            y=length-x
            if y>=160:
                certs[x]="single donor overlap at least 160";continue
            for aa in anchors:
                a,b=aa["a"],aa["b"]
                if (a<=x and b<=y) or (b<=x and a<=y):
                    certs[x]=[a,b];break
        valid=sorted(certs)
        profile.append(dict(length=length,covered=len(valid),all=len(valid)==length//2,
            open_splits=[x for x in range(1,length//2+1) if x not in certs],certificate=certs))
    q8=read(HERE/"outside8-97.json")["cuts"][0]
    ref=read(M/"276-partners-of-optimal-arms/input-arms.json")["published"]["Carlson"]["geometric_vertices"]
    win=[z for z in q8["examples"] if z["edges"]==98]
    assert len(win)==1 and shape(win[0]["vertices"])==shape(ref)
    verify(win[0]["vertices"],8)
    direct=[]
    for f in sorted(HERE.glob("whole-*.json")):
        d=read(f)
        assert d["complete"] and d["counts"]["placements"]==0 and d["exhaustive_pairs"]==d["counts"]["pairs"]
        direct.append(dict(cut=d["short"],source=f.name,pairs=d["exhaustive_pairs"]))
    out=dict(target=192,source_bank_size=1173,anchors=anchors,totals={k:sum(a["counts"][k] for a in anchors) for k in anchors[0]["counts"]},
         direct=direct,by_interval_length=profile,q8_control_matches_carlson=True,q8_pair_count=q8["pairs"])
    save(HERE/"coverage.json",out)
    print("Complete interval lengths:",[r["length"] for r in profile if r["all"]],out["totals"])

if __name__=="__main__":main()
