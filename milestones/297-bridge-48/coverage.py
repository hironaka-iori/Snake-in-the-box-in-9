"""Cover local changes by explicit boundary maps and length shifts."""
import json
from collections import Counter,defaultdict
from pathlib import Path

HERE=Path(__file__).resolve().parent


def read(name):
    return json.loads((HERE/name).read_text(encoding="utf8"))


def ledger(name):
    path=HERE/name
    if not path.exists():return {}
    with path.open(encoding="utf8") as f:
        return {r["id"]:r for r in map(json.loads,f)}


def main():
    catalogue=read("interfaces-archive-c2.json")
    patches=ledger("patches-archive-c2.jsonl")
    sat=ledger("patch-sat-archive-c2.jsonl")
    groups=defaultdict(list)
    raw={}
    for name,axes,side,cls,h,_,_ in catalogue["instances"]:
        key=f"{name}-{'_'.join(map(str,axes))}-{side}-192"
        groups[cls].append((key,h))
        if patches.get(key,{}).get("status")=="excluded":raw[key]="native"
        elif sat.get(key,{}).get("status")=="excluded":raw[key]="sat"
    assert len(groups)==len(catalogue["classes"])
    covered={}
    jobs=[]
    donors=Counter()
    for cls,cases in groups.items():
        successes=sorted((h,key) for key,h in cases if key in raw)
        best,representative=successes[-1] if successes else (-1,None)
        residual=[]
        for key,h in cases:
            if key in raw:covered[key]=[raw[key],key]
            elif h<=best:covered[key]=["boundary",representative]
            else:
                residual.append((h,key))
                donors[key.rsplit("-",3)[0]]+=1
        if residual:jobs.append(max(residual)[1])
    summary=dict(labelled=sum(map(len,groups.values())),classes=len(groups),
                 coverage=dict(Counter(r[0] for r in covered.values())),
                 remaining=sum(donors.values()),unresolved_classes=len(jobs),
                 unresolved_by_donor=dict(donors))
    (HERE/"coverage.json").write_text(json.dumps(dict(summary=summary,certificates=covered),separators=(",",":"))+"\n",encoding="utf8")
    (HERE/"pending-patches.json").write_text(json.dumps(jobs,separators=(",",":"))+"\n",encoding="utf8")
    print({k:v for k,v in summary.items() if k!="unresolved_by_donor"},flush=True)


if __name__=="__main__":main()
