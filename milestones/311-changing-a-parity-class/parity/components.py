"""Connected components of record shapes sharing prescribed sites on one parity."""
from collections import deque
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent


def distances(graph,start):
    seen={start:0};queue=deque([start])
    while queue:
        v=queue.popleft()
        for w in graph[v]-seen.keys():
            seen[w]=seen[v]+1;queue.append(w)
    return seen


def main(maxloss):
    classes=json.loads((HERE/"classes.json").read_bytes())["classes"]
    graph={i:set() for i in range(131)};results=[]
    for d in range(maxloss+1):
        complete={}
        for file in sorted(HERE.glob(f"equality-{d}-*.json")):
            data=json.loads(file.read_bytes())
            assert not data["novel"] and not data["totals"]["node_caps"] and not data["totals"]["label_caps"]
            for r in data["classes_finished"]:
                i=r["source_class"]
                if i in complete:assert complete[i]==r
                complete[i]=r
        assert set(complete)==set(range(len(classes)))
        for i,r in complete.items():
            for origin in classes[i]["sources"]:graph[origin["donor"]].update(r["record_ids"])
        assert all(i in graph[j] for i,L in graph.items() for j in L) and all(i in L for i,L in graph.items())
        unseen=set(graph);components=[]
        while unseen:
            group=set(distances(graph,min(unseen)));unseen-=group
            diameter=max(max(distances(graph,x).values()) for x in group)
            components.append(dict(members=sorted(group),diameter=diameter,
                                   edges=sum(len(graph[v])-1 for v in group)//2))
        results.append(dict(maximum_omissions=d,components=components,neighbours={i:sorted(G-{i}) for i,G in graph.items()}))
        print(d,[(len(r["members"]),r["edges"],r["diameter"]) for r in components])
    (HERE/f"components-through-{maxloss}.json").write_text(json.dumps(results,separators=(",",":"))+"\n",encoding="ascii")


if __name__=="__main__":main(int(sys.argv[1]))
