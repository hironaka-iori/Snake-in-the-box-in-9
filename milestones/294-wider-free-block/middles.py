"""Keep the connector from an archive image, then free both tails completely."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys
from search import HERE, closure, ProofVolumes

def catalogue():
    dim,path=closure.donors()["changed-9"]
    records={tag:(p,word) for tag,p,word in closure.records(dim)[0]}
    out={}
    for job in closure.cases("changed-9",dim,path,16,80,12):
        if len(job["blocks"])!=2:
            continue
        pins={path[i] for lo,hi in job["blocks"] for i in range(lo,hi+1)}
        for vs,(tag,perm,shift) in closure.compatible(job).items():
            p,word=records[tag]
            image=closure.affine(p,word,perm,shift)
            positions=[i for i,v in enumerate(image) if v in pins]
            mid=image[min(positions):max(positions)+1]
            key="".join(map(str,closure.shape(mid)))
            entry=out.setdefault(key,dict(path=mid,windows={},seed=tag,perm=perm,translation=shift))
            counts=entry["windows"]
            counts[job["start"]]=counts.get(job["start"],0)+1
    return out

def main():
    reps=catalogue()
    (HERE/"middles.json").write_text(json.dumps(reps,separators=(",",":"))+"\n")
    print("classes",len(reps),"sizes",sorted({len(v["path"]) for v in reps.values()}),flush=True)
    out=HERE/"middle-decisions.jsonl"
    done={r["id"]:r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    pack=ProofVolumes(HERE/"middle-proofs.zip")
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        for key,rep in reps.items():
            if done.get(key,{}).get("status") in ("witness","excluded"):
                continue
            path=rep["path"]
            job=dict(path=path,dimension=9,id=key,blocks=[(0,len(path)-1)],target=192)
            r=closure.decision(job,int(sys.argv[1]),work,tools,pack)
            with out.open("a",encoding="utf8") as f:
                f.write(json.dumps(r,separators=(",",":"))+"\n")
            print(len(path),r["status"],flush=True)
            if r["status"]=="witness":
                break

if __name__=="__main__":
    main()
