"""Regrow both ends of every new 189-edge path through the 192-edge threshold."""
from collections import Counter
import gzip
import json
from descend import HERE,old,load,dump


def main():
    _,closed=old.closure()
    known={old.shape(q) for q in closed}
    sources={}
    for f in sorted(HERE.glob("level-*.json.gz")):
        if f.name=="level-1.json.gz":continue
        for i,r in enumerate(load(f)["paths"]):
            q=r["path"]
            if len(q)==190:sources.setdefault(old.shape(q),[q,set()])[1].add("facet")
    for name in ("joins","closure"):
        with gzip.open(HERE/"tips"/(name+"-witnesses.jsonl.gz"),"rt") as stream:
            for line in stream:
                q=json.loads(line)["path"]
                if len(q)==190:sources.setdefault(old.shape(q),[q,set()])[1].add(name)
    for r in old.read(HERE/"bridges-10.json")["paths"]:
        if len(r["path"])==190:sources.setdefault(old.shape(r["path"]),[r["path"],set()])[1].add("bridge")
    neighbours=[{u^(1<<j) for j in range(9)} for u in range(512)]
    maxima=Counter(); facet_maxima=Counter();fresh={};images={};facet_images={}
    for key,(q,groups) in sources.items():
        assert key not in known
        top=189;paths=[q]
        for depth in range(3):
            extras={}
            for l in paths:
                occupied=set(l)
                for ray in (l,l[::-1]):
                    for w in neighbours[ray[-1]]-occupied:
                        if neighbours[w]&occupied=={ray[-1]}:
                            p=ray+[w];k=old.shape(p);extras[k]=p
                            images.setdefault(len(p)-1,set()).add(k)
                            if "facet" in groups:facet_images.setdefault(len(p)-1,set()).add(k)
                            if k not in known and k not in fresh:
                                old.valid(p,9);fresh[k]=dict(path=p,source_parent=q,source_groups=sorted(groups))
                                if len(p)>=193:old.save(HERE/"longer-snake.json",fresh[k])
            if not extras:break
            paths=list(extras.values());top+=1
        maxima[top]+=1
        if "facet" in groups:facet_maxima[top]+=1
    summary=dict(parents=len(sources),exact_maxima_through_192=dict(maxima),return_parents=sum(facet_maxima.values()),
                 return_parent_maxima_through_192=dict(facet_maxima),images={i:len(s) for i,s in images.items()},
                 return_images={i:len(s) for i,s in facet_images.items()},new_shapes=dict(Counter(len(k) for k in fresh)))
    dump(HERE/"regrowth-witnesses.json.gz",list(fresh.values()))
    old.save(HERE/"regrowth.json",summary);print(summary)


if __name__=="__main__":main()
