"""Measure the component orders of the three exhibited stacks in actual Q9 coordinates."""
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent

def main():
    data=json.loads((HERE/"six-stacks.json").read_bytes());rows=[]
    for r in data["rows"]:
        d=r["omitted_distance"];labels=[s for s in range(1,8) if s!=(1<<d)-1]
        vertices={64*s+v for s,mask in zip(labels,r["example"]) for v in range(64) if mask>>v&1}
        assert len(vertices)==192
        sizes=[]
        while vertices:
            queue=[vertices.pop()]
            for v in queue:
                for a in range(9):
                    w=v^(1<<a)
                    if w in vertices:vertices.remove(w);queue.append(w)
            sizes.append(len(queue))
        assert max(sizes)==r["largest_component_bound"]
        rows.append(dict(distance=d,component_orders=sorted(sizes,reverse=True)))
    survivor=json.loads((HERE/"five-survivors.json").read_bytes())
    assert len(survivor)==1 and len(set(survivor[0]["seq"]))==1
    mask=survivor[0]["required"]
    assert mask in [sum(1<<v for v in range(64) if v.bit_count()%2==p) for p in (0,1)]
    out=dict(component_attainers=rows,five_common_mask=mask)
    (HERE/"attainers.json").write_text(json.dumps(out,separators=(",",":"))+"\n")
    print(out,flush=True)

if __name__=="__main__":main()
