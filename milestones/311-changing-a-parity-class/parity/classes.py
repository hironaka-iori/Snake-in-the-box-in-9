"""Identify record parity supports up to all cube isometries."""
from collections import Counter,defaultdict
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/"297-bridge-48"))
from face_audit import profiles,distances_signature,isometry,permute


def main():
    donors=[r["vertex_sequence"] for r in json.loads((M.parent/"work/bank9.json").read_bytes())]
    buckets=defaultdict(list); classes=[]
    for i,p in enumerate(donors):
        for j in (0,1):
            s=frozenset(p[j::2]);ds=profiles(s,9);k=distances_signature(ds)
            for a,ad,ix in buckets[k]:
                transform=isometry(s,a,9,ds,ad)
                if transform is not None:break
            else:
                ix=len(classes);classes.append(dict(points=sorted(s),sources=[]))
                a=s;buckets[k].append((s,ds,ix));transform=0,list(range(9))
            shift,axes=transform
            assert {permute(v,axes)^shift for v in s}==a
            classes[ix]["sources"].append(dict(donor=i,side=j,permutation=axes,translation=shift))
    result=dict(labelled_occurrences=2*len(donors),distance_signatures=len(buckets),classes=classes)
    (HERE/"classes.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="ascii")
    print(len(classes),len(buckets),Counter(len(r["sources"]) for r in classes))


if __name__=="__main__":main()
