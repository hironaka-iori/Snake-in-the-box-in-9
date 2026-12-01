"""Transfer a verified exclusion when an isometry carries all its pins into another case."""
from collections import defaultdict
from itertools import permutations
from pathlib import Path
import json
import sys
from blocks import HERE, donors
sys.path.insert(0,str(HERE/"peers"))
from search_peers import edges, signature


def pins(row,bank):
    path=bank[row["seed"]][1]
    return [tuple(path[a:b+1]) for a,b in row["blocks"]]


def find_map(src,dst):
    segment=max(src,key=len)
    size=len(segment)
    all_source={v for s in src for v in s}
    all_dest={v for s in dst for v in s}
    if len(all_source)>len(all_dest):
        return None
    key,axes=signature(edges(segment))
    for s in dst:
        for i in range(len(s)-size+1):
            part=s[i:i+size]
            for run in (part,part[::-1]):
                k,labels=signature(edges(run))
                if k!=key:
                    continue
                spare=sorted(set(range(9))-set(axes))
                for ext in permutations(sorted(set(range(9))-set(labels))):
                    mapping=dict(zip(axes,labels));mapping.update(zip(spare,ext))
                    perm=[mapping[a] for a in range(9)]
                    def apply(v):
                        return sum(1<<j for bit,j in enumerate(perm) if v&(1<<bit))
                    shift=run[0]^apply(segment[0])
                    if {apply(v)^shift for v in all_source}<=all_dest:
                        return dict(axis_images=perm,translation=shift)
    return None


def effective(folder,bank):
    rows={}
    for p in sorted(folder.glob("*.jsonl")):
        for line in p.read_bytes().splitlines():
            r=json.loads(line)
            if r["dimension"]==9:
                rows[r["id"]]=r
    excluded=[(r,pins(r,bank)) for r in rows.values() if r["status"]=="excluded"]
    result={}
    for r in rows.values():
        if r["status"]!="open":
            continue
        dest=pins(r,bank)
        for prior,source in excluded:
            if prior["target"]!=r["target"]:
                continue
            proof=find_map(source,dest)
            if proof:
                result[r["id"]]=dict(source=prior["id"],**proof)
                break
    return result


if __name__=="__main__":
    data=donors()
    result={name:effective(HERE/name,data) for name in ("compact","closure")}
    (HERE/"transferred.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print({name:len(v) for name,v in result.items()})
