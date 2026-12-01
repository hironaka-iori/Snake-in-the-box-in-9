"""Catalogue transverse facets of verified unarchived 190-edge recombinations."""
import argparse,json
from corpus import frame,HERE
from run import valid


def main(limit,target):
    src=f"extended-{target}-harvest{limit}.json"
    found=json.loads((HERE/src).read_bytes())
    original=json.loads((HERE/"extended.json").read_bytes())
    archive={bytes(r["points"]) for r in original}
    new={};totals=[]
    for i,row in enumerate(found.get("distinct_snakes",[])):
        q=row["path"];valid(q,9)
        if len(q)>target+1:continue
        assert len(q)==target+1
        different=0
        for a in range(9):
            for s in (0,1):
                runs=[];fresh=True
                for w in q:
                    if (w>>a)&1!=s:fresh=True;continue
                    if fresh:runs.append([]);fresh=False
                    runs[-1].append((w&((1<<a)-1))|((w>>(a+1))<<a))
                key=frame(runs)
                if key in archive:continue
                different+=1
                new.setdefault(key,dict(points=list(key),sources=[]))["sources"].append([i,a,s])
        totals.append(different)
    result=dict(source_parent_file=src,parents=len(totals),
                new_occurrences=sum(totals),new_occurrences_by_parent=totals,new_classes=list(new.values()))
    dest="offspring.json" if target==190 else "descent.json"
    (HERE/dest).write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print(result["parents"],result["new_occurrences"],len(new),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--limit",type=int,default=64);p.add_argument("--target",type=int,default=190);a=p.parse_args();main(a.limit,a.target)
