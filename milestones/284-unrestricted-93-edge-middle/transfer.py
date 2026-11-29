"""Locate the certified intervals among the archived paths and retain a complete donor witness."""
from collections import Counter
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(next(HERE.parent.glob("282-*"))))
from middles import BASE, check, read, save
sys.path.insert(0,str(BASE))
from archive import input_paths
from overlap import literal_isometry, normal, transitions

def key(w):
    return min(normal(w),normal(w[::-1]))

def main():
    data=read(HERE/"decisions.json")
    covered={k:r["core"] for k,r in data.items() if set(r["cases"])=={"0","1"} and all(s["status"]=="excluded" for s in r["cases"].values())}
    leaves=read(HERE/"branches.json")
    central=data["central-89"]
    if central["cases"]["0"]["status"]=="excluded" and set(leaves)=={"left-only","left-absent"} and all(r["status"]=="excluded" for r in leaves.values()) and "central-91" in covered:
        covered["central-89"]=central["core"]
    summary={k:Counter() for k in covered}
    hits={k:{} for k in covered}
    donors={}
    keys={k:key(transitions(m)) for k,m in covered.items()}
    for tag,path in input_paths():
        w=transitions(path)
        for k,core in covered.items():
            n=len(core)-1
            for i in range(len(w)-n+1):
                if key(w[i:i+n])!=keys[k]: continue
                assert literal_isometry(core,path[i:i+n+1])
                hits[k].setdefault(tag,[]).append(i)
                if tag.startswith("191-") and k not in donors:
                    check(path)
                    assert len(path)==len(set(path))==192 and all(((v^t).bit_count()==1)==(b==a+1) for a,v in enumerate(path) for b,t in enumerate(path) if b>a)
                    donors[k]=dict(tag=tag,offset=i,path=path)
        for k in covered:
            if tag in hits[k]: summary[k][tag.split("-")[0]]+=1
    assert set(donors)==set(covered)
    save(HERE/"archive.json",dict(summary=summary,hits=hits,donors=donors))
    print(summary)
if __name__=="__main__": main()
