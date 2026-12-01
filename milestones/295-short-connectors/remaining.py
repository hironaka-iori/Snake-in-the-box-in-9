"""List the unexcluded shortest middles with their explicit joining coordinates."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent

def rows(name):
    return [json.loads(line) for line in (HERE/name).read_bytes().splitlines()]

def main():
    cat=json.loads((HERE/"connectors.json").read_bytes())
    cases=cat["classes"]
    exact={r["id"]:r for r in rows("geodesic-face192.jsonl")}
    assert cases.keys()==exact.keys()
    excluded={k for k,r in exact.items() if r["status"] in ("excluded","capacity")}
    for r in rows("groups.jsonl"):
        if r["status"] in ("excluded","capacity"):
            excluded.update(r["keys"])
    lower={}
    for p in HERE.glob("arms*.jsonl"):
        for row in rows(p.name):
            for r in row["decisions"]:
                k=r["shape"]
                lower[k]=max(lower.get(k,0),r["edges"])
    for r in rows("repair.jsonl"):
        if r["status"]=="witness":
            p=set(r["path"])
            for k,c in cases.items():
                if set(c["path"])<=p:
                    lower[k]=max(lower.get(k,0),r["length"])
    result=[]
    for k in cases.keys()-excluded:
        case=cases[k]
        result.append(dict(shape=k,occurrences=case["occurrences"],middle_vertices=len(case["path"]),
                           verified_lower=lower[k],face_upper=exact[k]["edge_upper"],status=exact[k]["status"]))
    result.sort(key=lambda r:(-r["verified_lower"],r["middle_vertices"],r["shape"]))
    (HERE/"remaining.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print("excluded",len(excluded),"remaining",len(result))

if __name__=="__main__": main()
