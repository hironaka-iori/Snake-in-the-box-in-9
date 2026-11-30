"""Classify both alternating anchor sets, transferring by translations, coordinate permutations and reversal."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile,ZIP_STORED
import json
import sys
from anchors import HERE,decide,rebuild,save,fixed
from corners import donors,inputs,shape,project

def records():
    for tag,d,p,a in donors():yield tag,d,p,a
    for tag,d,p in inputs():
        if tag.startswith("191-"):
            for a in range(d):yield tag,d,p,a

def representatives():
    groups={}
    for tag,d,p,a in records():
        q=project(p,a);w=shape(q)
        k=str(d)+"-"+sha256(w).hexdigest()
        item=groups.setdefault(k,dict(dimension=d,axis=a,q=q,signature=w.hex(),occurrences=[]))
        assert bytes.fromhex(item["signature"])==w
        item["occurrences"].append([tag,a])
    return groups

def archive(folder,r,pack):
    if r["status"]=="excluded":
        p=folder/"proofs"/r["proof"]
        if p.name not in pack.NameToInfo:pack.write(p,p.name)
        p.unlink()
    r.pop("domain_sizes")
    r.pop("anchors")
    return r

if __name__=="__main__":
    groups=representatives()
    save(HERE/"projections.json",groups)
    out=HERE/"archive-results.jsonl"
    done=set()
    if out.exists():
        done={(r["key"],r["offset"]) for r in map(json.loads,out.read_bytes().splitlines())}
    with TemporaryDirectory() as tmp:
        folder=Path(tmp);tools=rebuild.masks.compilers(folder)
        with ZipFile(HERE/"archive-proofs.zip","a",compression=ZIP_STORED) as pack, out.open("ab") as log:
            for index,(k,g) in enumerate(groups.items()):
                d=g["dimension"];q=g["q"];a=g["axis"];target=192 if d==9 else 99
                for off in (0,1):
                    if (k,off) in done:continue
                    an=fixed(len(q),2,off)
                    rec=dict(key=k,offset=off)
                    r=decide(folder,q,a,d,an,len(q)-1,1,folder,tools,6)
                    rec["different"]=archive(folder,r,pack)
                    if r["status"]!="excluded":
                        s=decide(folder,q,a,d,an,target,1,folder,tools,10)
                        rec["longer"]=archive(folder,s,pack)
                    log.write((json.dumps(rec,separators=(",",":"))+"\n").encode());log.flush()
                    if any(z.get("length",0)>=192 for z in [r,rec.get("longer",{})]) and d==9:
                        print("Longer construction",k,off);sys.exit(0)
                if index%100==0:print(index,len(groups),flush=True)
    print("Finished",len(groups))
