"""Independently verify the complete-right-arm optima in a ranked search ledger."""
import argparse
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
PREV=HERE.parent.parent/"295-short-connectors"
LAST=HERE.parent.parent/"296-escaping-inherited-prefixes"
sys.path.insert(0,str(LAST))
from witness_audit import check_path,masks,read

ADJ=[frozenset(v^(1<<d) for d in range(9)) for v in range(512)]


def component(start,vertices):
    queue=[start]
    seen={start}
    for v in queue:
        added=(ADJ[v]&vertices)-seen
        seen.update(added)
        queue.extend(added)
    return seen


def upper_check(core,r,ceilings,prohibited):
    fixed=set(core)|set(r)
    tip=core[0]
    free={v for v in range(512) if v not in fixed and ADJ[v]&fixed<={tip}}
    active=component(tip,free|{tip})
    tail=[tip]
    visits=0
    patterns={}
    for k,rows in prohibited.items():
        patterns[k]={left for left,right in rows if tuple(r[1:len(right)+1])==right}
        assert () not in patterns[k]
    def search(v,avail,categories):
        nonlocal visits
        visits+=1
        prefix=tuple(tail[1:])
        live=tuple(x for x in categories if x=="all" or prefix not in patterns[x])
        score=len(core)-1+len(r)-1+len(prefix)
        assert all(score<=ceilings[k] for k in live)
        # Reaching the cap needs alternating colours starting with the current tip.
        same=sum((u^v).bit_count()%2==0 for u in avail)
        extra=min(2*same,2*(len(avail)-same)+1)-1
        if score+extra<=min(ceilings[k] for k in live):return
        next_space=avail-ADJ[v]-{v}
        for w in ADJ[v]&avail:
            tail.append(w)
            search(w,component(w,next_space|{w}),live)
            tail.pop()
    search(tip,active,("all","escaped191","escaped192"))
    return visits


def main(args):
    data=read(HERE/args.input)
    core,=[r["path"] for r in read(PREV/"connectors.json")["classes"].values()
           if len(r["path"])==81 and r["occurrences"][0]["interior"]==[48]]
    raw=masks()[48]
    first={(tuple(reversed(a)),z) for name,rows in raw.items() if name!="patterns192" for a,z in rows}
    prohibited={"escaped191":first,"escaped192":first|{(a[::-1],b) for a,b in raw["patterns192"]}}
    audited=[]
    seen=set()
    for row in data["right_cases"]:
        r=row["right"]
        assert tuple(r) not in seen and r[0]==core[-1]
        seen.add(tuple(r))
        for key,l in row["left"].items():
            assert l[0]==core[0]
            path=l[:0:-1]+core+r[1:]
            check_path(path)
            assert row["edges"][key]==len(path)-1
            if key in prohibited:
                assert not any(tuple(l[1:1+len(a)])==a and tuple(r[1:1+len(b)])==b for a,b in prohibited[key])
        if row["exhaustive"]:
            visits=upper_check(core,r,row["edges"],prohibited)
            audited.append(dict(case=len(seen)-1,independent_nodes=visits))
    for field in ("best","before_unrestricted","best_with_rebuilt_arm"):
        for key,row in data[field].items():
            path=row["path"]
            check_path(path)
            i=path.index(core[0])
            assert path[i:i+81]==core and len(path)==row["edges"]+1
            if key in prohibited:
                left=path[:i][::-1]
                right=path[i+81:]
                assert not any(tuple(left[:len(a)])==a and tuple(right[:len(b)])==b for a,b in prohibited[key])
    out=dict(checked_cases=len(seen),exhaustive_replays=len(audited),
             independent_nodes=sum(r["independent_nodes"] for r in audited),cases=audited)
    (HERE/args.output).write_text(json.dumps(out,separators=(",",":"))+"\n",encoding="utf8")
    print(out["checked_cases"],out["exhaustive_replays"],out["independent_nodes"],flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--input",default="ranked-right.json")
    ap.add_argument("--output",default="ranked-right-audit.json")
    main(ap.parse_args())
