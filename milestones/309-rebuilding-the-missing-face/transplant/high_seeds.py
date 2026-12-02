"""Retain inequivalent high constructions with their prescribed face in one frame."""
import argparse
from collections import Counter
from scan import HERE,load,save
from witness import canonical_frame,checked

def key(q):
    w=[(v^u).bit_length()-1 for v,u in zip(q,q[1:])]
    def norm(seq):
        d={};return bytes(d.setdefault(x,len(d)) for x in seq)
    return min(norm(w),norm(w[::-1]))

def main(a):
    seen=set();seeds=[]
    for name in a.inputs:
        d=load(HERE/(name+".json"))
        for r in d["examples"]:
            if r["edges"]<a.minimum or not r["whole_face"]:continue
            q=r["vertices"];k=key(q)
            if k in seen:continue
            seen.add(k);checked(q,9);frame,pi,shift,target=canonical_frame(q,r["source"],9)
            seeds.append(dict(edges=len(frame)-1,vertices=frame,source=r["source"],bank=d["bank"],
                input=name,axes=pi,translation=shift))
    seeds.sort(key=lambda r:-r["edges"])
    save(HERE/(a.name+".json"),dict(dimension=9,minimum=a.minimum,face_vertices=target,canonical_transition_classes=len(seeds),seeds=seeds))
    print(Counter(r["edges"] for r in seeds),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("name");p.add_argument("minimum",type=int);p.add_argument("inputs",nargs="+")
    main(p.parse_args())
