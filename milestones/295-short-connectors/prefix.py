"""Fix the first k vertices of one inherited tail, then allow both ends to grow freely."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import json
import sys
from arms import Donors, Tails, HOOD
from tail_partition import HERE, closure, ProofVolumes, allowed_and_bound

def catalogue(count):
    data=json.loads((HERE/"connectors.json").read_bytes())
    seed=closure.donors()["changed-9"][1]
    pair=data["pairs"]["88-forward-reverse"]
    a,b=[seed[lo:hi+1] for lo,hi in pair["blocks"]]
    b=b[::-1]
    donors=Donors([a[::-1],b],True)
    left=Tails(a[::-1],b,donors)
    right=Tails(b,a,donors)
    classes={}
    for bridge in (48,305):
        middle=a+[bridge]+b
        assert len(middle)==81
        for side,bank in (("left",left),("right",right)):
            for i,n in enumerate(bank.size):
                if n!=count or bank.mask[i]&HOOD[bridge]:
                    continue
                tail,source=bank.witness(i)
                p=tail[::-1]+middle if side=="left" else middle+tail
                closure.cube.verify(p)
                k="".join(map(str,closure.shape(p)))
                row=classes.setdefault(k,dict(path=p,examples=[]))
                row["examples"].append(dict(bridge=bridge,side=side,source=source,tail=tail))
    return classes

def run(n,threshold,seconds):
    cat=HERE/f"prefix{n}.json"
    if cat.exists():
        data=json.loads(cat.read_bytes())
    else:
        data=catalogue(n)
        cat.write_text(json.dumps(data,separators=(",",":"))+"\n")
    print("classes",len(data),flush=True)
    out=HERE/f"prefix{n}-at{threshold}.jsonl"
    prior={r["id"]:r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    pack=ProofVolumes(HERE/f"prefix{n}-at{threshold}-proofs.zip")
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        for k,entry in data.items():
            if k in prior and "--unvisited" in sys.argv[4:]:
                continue
            if prior.get(k,{}).get("status") in ("excluded","witness","capacity"):
                continue
            p=entry["path"]
            possible,cap=allowed_and_bound(p,False)
            if cap<threshold:
                row=dict(id=k,target=threshold,edge_upper=cap,status="capacity")
            else:
                job=dict(id=k,dimension=9,path=p,blocks=[(0,len(p)-1)],target=threshold,edge_upper=cap)
                with patch.object(closure.degree_model,"possibilities",return_value=possible):
                    row=closure.decision(job,seconds,work,tools,pack)
            with out.open("a",encoding="utf8") as f:
                print(json.dumps(row,separators=(",",":")),file=f)
            if row["status"]=="witness":
                closure.cube.verify(row["path"])
                assert set(p)<=set(row["path"])
                print(row["length"],entry["examples"][0]["bridge"],flush=True)
                if row["length"]>=191:
                    return

if __name__=="__main__":
    run(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]))
