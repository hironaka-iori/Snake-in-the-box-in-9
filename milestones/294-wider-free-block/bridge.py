"""Seek an unarchived 191-edge completion of the one-vertex bridge at start 88."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys
from search import HERE, closure, ProofVolumes
import middle_capacity

def parent():
    data=json.loads((HERE/"short-middles.json").read_bytes())
    cores=[v for v in data["classes"].values() if len(v["path"])==81]
    assert len(cores)==1
    record=cores[0]
    _,p=closure.donors()[record["donor"]]
    q=closure.affine(p,closure.edges(p),record["perm"],record["translation"])
    a,b=record["indices"]
    assert q[a:b+1]==record["path"]
    return q,a,b

def main():
    path,a,b=parent()
    # Extra retained vertices immediately precede or follow the known bridge.
    extensions=[(0,0),(20,0),(0,16),(8,8),(12,0),(0,8),(4,4)]
    out=HERE/"bridge-decisions.jsonl"
    prior={r["id"]:r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    pack=ProofVolumes(HERE/"bridge-proofs.zip")
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        for left,right in extensions:
            p=path[a-left:b+right+1]
            key=f"left{left}-right{right}"
            if prior.get(key,{}).get("status") in ("excluded","witness","capacity"):
                continue
            job=dict(path=p,dimension=9,id=key,blocks=[(0,len(p)-1)],target=191,left=left,right=right)
            row=middle_capacity.decide(job,int(sys.argv[1]),work,tools,pack)
            if row["status"]=="witness":
                assert closure.shape(row["path"]) not in closure.records(9)[1]
            with out.open("a",encoding="utf8") as f:
                f.write(json.dumps(row,separators=(",",":"))+"\n")
            print(key,row["status"],flush=True)
            if row["status"]=="witness" or (not left and not right and row["status"]!="open"):
                break

if __name__=="__main__":
    main()
