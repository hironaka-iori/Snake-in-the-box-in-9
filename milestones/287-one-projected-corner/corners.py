"""Swap one pair of adjacent projected flips; optimise crossings on every interval containing the corner."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

HERE=Path(__file__).resolve().parent
PREV=next(HERE.parent.glob("286-*"))
sys.path.insert(0,str(PREV))
from project import inputs,project,save,verify
from prefix import CSC
from overlap import normal,transitions

def shape(p):
    w=transitions(p)
    return min(normal(w),normal(w[::-1]))

def donors():
    records=json.loads((PREV/"projection-results.json").read_bytes())["rows"]
    for tag,d,p in inputs():
        if not (tag.startswith("190-") or tag.startswith("q8-")):continue
        for axis in range(d):
            row=records[tag][str(axis)]
            if tag=="190-537" or (tag.startswith("190-") and row["maximum"]==191) or tag.startswith("q8-"):
                yield tag,d,p,axis

def compiler(tmp):
    src=(PREV/"Lift.cs").read_bytes()
    assert sha256(src).hexdigest()==json.loads((PREV/"projection-results.json").read_bytes())["worker_source_sha256"]
    assert src.count(b"class Lift {")==1
    (tmp/"Lift.cs").write_bytes(src.replace(b"class Lift {",b"partial class Lift {"))
    exe=tmp/"Corners.exe"
    subprocess.run([CSC,"/nologo","/optimize+","/main:Corners","/out:"+str(exe),str(tmp/"Lift.cs"),str(HERE/"Corners.cs")],check=True)
    return exe

if __name__=="__main__":
    bank={shape(p):tag for tag,d,p in inputs() if tag.startswith("191-")}
    axes={(tag,axis):(d,project(p,axis)) for tag,d,p,axis in donors()}
    results={}
    best={}
    with TemporaryDirectory() as raw:
        tmp=Path(raw)
        exe=compiler(tmp)
        inp=tmp/"axes.tsv";out=tmp/"results.tsv"
        inp.write_text("".join(f"{tag}\t{a}\t{d}\t"+",".join(map(str,q))+"\t"+str(-1 if tag=="190-537" or d==8 else 190)+"\n" for (tag,a),(d,q) in axes.items()))
        subprocess.run([str(exe),str(inp),str(out)],check=True)
        for line in out.read_text().splitlines():
            tag,a,i,l,r,windows,v,rawpath=line.split("\t")
            a,i,l,r,windows,v=map(int,(a,i,l,r,windows,v))
            d,q=axes[tag,a];alt=q[i-1]^q[i]^q[i+1]
            assert windows==(i-l)*(r-i)
            assert alt not in q[l:r+1]
            entry=results.setdefault(tag,{}).setdefault(str(a),dict(lengths=[],windows=0))
            assert len(entry["lengths"])==i-1
            entry["windows"]+=windows
            entry["lengths"].append(v if rawpath else None)
            if rawpath:
                p=list(map(int,rawpath.split(",")))
                verify(p)
                assert max(p)<1<<d and len(p)==v+1
                proj=project(p,a);start=q.index(proj[0]);end=q.index(proj[-1])
                c=q[start:end+1];assert l<=start<i<end<=r
                c[i-start]=alt;assert c==proj
                family=tag if tag=="190-537" else ("q8" if d==8 else "other-190")
                if family not in best or v>best[family]["length"]:
                    best[family]=dict(length=v,tag=tag,axis=a,corner=i,start=start,end=end,path=p,archive_shape=bank.get(shape(p)))
    assert all(len(results[k][str(a)]["lengths"])==len(q)-2 for (k,a),(d,q) in axes.items())
    save(HERE/"corners.json",dict(axes=results,examples=best))
    for kind in ("190","q8"):
        items=[r for tag,ar in results.items() if tag.startswith(kind) for r in ar.values()]
        hist=Counter(v for r in items for v in r["lengths"])
        print(kind,len(items),sum(r["windows"] for r in items),len([v for r in items for v in r["lengths"]]),max(v for v in hist if v is not None),hist[191],flush=True)
    print("focus axis zero",Counter(results["190-537"]["0"]["lengths"]))
