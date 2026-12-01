"""Generate new facet forests around the 19 joined walks with an interior chord."""
import json
from collections import Counter
from corpus import frame,HERE

NEAR=[{v^(1<<i) for i in range(8)} for v in range(256)]


def components(s):
    adjacency={v:NEAR[v]&s for v in s}
    if any(len(n)>2 for n in adjacency.values()) or sum(not n for n in adjacency.values())>2:return []
    remain=set(s);runs=[]
    for v,n in adjacency.items():
        if len(n)>1 or v not in remain:continue
        q=[];w=v
        while w in remain:
            q.append(w);remain.remove(w);nxt=adjacency[w]&remain
            if not nxt:break
            w=next(iter(nxt))
        runs.append(q)
    return [] if remain else runs


def main():
    archive=json.loads((HERE/"extended.json").read_bytes())
    seeds=json.loads((HERE/"extended-192-near3.json").read_bytes())["near"]
    indices=sorted({r[k] for r in seeds for k in ["first","second"] if len(r["chords"])==1
                    and 0<r["chords"][0][0] and r["chords"][0][1]+1<len(r["path"])})
    assert len(indices)==25
    known={bytes(r["points"]) for r in archive}
    new={};attempts=Counter()
    for i in indices:
        s=set(archive[i]["points"])
        def record(off,on,kind):
            t=s.difference(off).union(on);runs=components(t)
            if not runs:return
            attempts[kind]+=1
            key=frame(runs)
            if key not in known and key not in new:
                new[key]=dict(points=list(key),base=i,removed=list(off),added=list(on),move=kind)
        for v in range(256):
            if v in s:record([v],[],"remove")
            else:record([],[v],"add")
        for v in sorted(s):
            n=sorted(NEAR[v]&s)
            if len(n)==2:
                w=v^n[0]^n[1]
                if w not in s:record([v],[w],"corner")
            elif len(n)==1:
                for w in sorted(NEAR[n[0]]-s):record([v],[w],"tip")
    (HERE/"perturbed.json").write_text(json.dumps(dict(base_corpus="extended.json",seed_classes=indices,
        valid_edits=dict(attempts),new_classes=list(new.values())),separators=(",",":"))+"\n",encoding="utf8")
    print(len(indices),dict(attempts),len(new),flush=True)


if __name__=="__main__":main()
