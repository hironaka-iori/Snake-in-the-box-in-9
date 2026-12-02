"""Independently check a transplant and put its face in the shared coordinate frame."""
from itertools import permutations
import sys
from scan import HERE,PREVIOUS,donors,load,save,vertices

def checked(q,n):
    assert len(q)==len(set(q)) and all(0<=v<1<<n for v in q)
    adjacent=[(i,j) for i,v in enumerate(q) for j in range(i+1,len(q)) if (v^q[j]).bit_count()==1]
    assert adjacent==[(i,i+1) for i in range(len(q)-1)]

def canonical_frame(q,t,n):
    axes,base=t["axes"],t["fixed"];inside=[a for a in range(n) if axes>>a&1];outside=[a for a in range(n) if a not in inside]
    target=set(next(r["vertices"] for r in load(PREVIOUS/"theory/direct_faces.json")["orbits_of_16"] if r["orbit"]==960))
    F=set(vertices(t["mask"],axes,base));best=None
    for perm in permutations(range(5)):
        rule=[(perm[inside.index(i)] if i in inside else 5+outside.index(i)) for i in range(n)]
        image=lambda v:sum(1<<axis for i,axis in enumerate(rule) if v>>i&1)
        mapped=[image(x^base) for x in F]
        for d in range(32):
            if {x^d for x in mapped}!=target:continue
            frame=[image(v^base)^d for v in q]
            if best is None or frame<best[0]:best=(frame,list(rule),image(base)^d)
    frame,rule,delta=best;checked(frame,n)
    assert {v for v in frame if v<32}==target
    return frame,rule,delta,sorted(target)

def main():
    r=load(HERE/(sys.argv[1]+".json"));n,bank=donors(r["bank"])
    e=max(r["examples"],key=lambda item:item["edges"]);q=e["vertices"];t=e["source"];checked(q,n)
    F=set(vertices(t["mask"],t["axes"],t["fixed"]))
    assert {v for v in q if v&~t["axes"]==t["fixed"]}==F
    l,u=t["interval"];retained=bank[t["source"]][l:u+1]
    alignments=[(i,rev) for rev,p in ((False,q),(True,q[::-1])) for i in range(len(q)-len(retained)+1) if p[i:i+len(retained)]==retained]
    assert alignments
    frame,rule,delta,target=canonical_frame(q,t,n)
    inside=[i for i,v in enumerate(frame) if v<32];runs=[]
    for i in inside:
        if runs and runs[-1][-1]+1==i:runs[-1].append(i)
        else:runs.append([i])
    assert sorted(map(len,runs))==[1,1,7,7]
    data=dict(dimension=n,edges=len(q)-1,vertices=frame,face_vertices=target,face_free_axes=list(range(5)),
        face_fixed_value=0,face_visit_ranges=[[s[0],s[-1]] for s in runs],source=t,source_to_frame_axes=rule,
        source_to_frame_xor=delta,retained_interval_in_target=alignments,source_frame_vertices=q,
        verification=dict(vertex_pairs=len(q)*(len(q)-1)//2,adjacent_pairs=len(q)-1,complete=True))
    save(HERE/f"snake-{len(q)-1}.json",data)
    print(len(q)-1,rule,delta,data["face_visit_ranges"],alignments,flush=True)

if __name__=="__main__":main()
