"""Change an interior corner of an archived middle and rebuild both tails freely."""
from search import HERE, closure, ProofVolumes
from tempfile import TemporaryDirectory
import middle_capacity
from pathlib import Path
import json
import sys

def main():
    originals=json.loads((HERE/"middles.json").read_bytes())
    classes={}
    total=0
    for source,entry in originals.items():
        p=entry["path"]
        occupied=set(p)
        for i in range(1,len(p)-1):
            w=p[i-1]^p[i]^p[i+1]
            if w in occupied or occupied.intersection(closure.cube.NEAR[w])!={p[i-1],p[i+1]}:
                continue
            q=p[:]
            q[i]=w
            closure.cube.verify(q)
            key="".join(map(str,closure.shape(q)))
            data=classes.setdefault(key,dict(path=q,source=source,index=i,derivations=0))
            data["derivations"]+=1
            total+=1
    (HERE/"changed-middles.json").write_text(json.dumps(classes,separators=(",",":"))+"\n")
    print("flips",total,"classes",len(classes),flush=True)
    out=HERE/"changed-middle-decisions.jsonl"
    prior={r["id"]:r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    reuse={}
    for name in ("middle-decisions.jsonl","short-middle-decisions.jsonl"):
        p=HERE/name
        if p.exists():
            for r in map(json.loads,p.read_bytes().splitlines()):
                if r.get("status")=="excluded" and "cnf_sha256" in r:
                    reuse[r["id"]]=(name,r["cnf_sha256"])
    pack=ProofVolumes(HERE/"changed-middle-proofs.zip")
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        for key,entry in classes.items():
            if prior.get(key,{}).get("status") in ("witness","excluded","transferred","capacity"):
                continue
            if key in reuse:
                r=dict(id=key,status="transferred",source=reuse[key])
            else:
                q=entry["path"]
                job=dict(path=q,dimension=9,id=key,blocks=[(0,len(q)-1)],target=192)
                r=middle_capacity.decide(job,int(sys.argv[1]),work,tools,pack)
            with out.open("a",encoding="utf8") as f:
                f.write(json.dumps(r,separators=(",",":"))+"\n")
            if r["status"]=="witness":
                print("witness",r["length"],flush=True)
                break
if __name__=="__main__":
    main()
