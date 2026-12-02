"""Independently enumerate all subsets for each radius and replay the surviving graphs."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations
import json
import subprocess
from tempfile import TemporaryDirectory
from certify import augmented_edges, exclusion_tree, replay
from unrestricted import CSC,HERE,sources


def main(group,loss,start,count):
    donors=sources(group);target=len(donors[0])
    parents=list(dict.fromkeys(tuple(sorted(p[off::2])) for p in donors for off in range(2)))
    parts={}
    for name in HERE.glob(f"radius-{group}-{loss}-*.json"):
        data=json.loads(name.read_bytes())
        if data["marked_required"]:continue
        for row in data["cases"]:parts[row["index"]]=row
    selected=list(range(start,min(len(parents),start+count)))
    assert all(i in parts for i in selected)
    states={};audits=[]
    stem=f"audit-{group}-{loss}-{start}-{selected[-1]+1}"
    volume=HERE/(stem+"-trees.jsonl.gz")
    with TemporaryDirectory() as tmp,gzip.open(volume,"wt",encoding="ascii") as gz:
        from pathlib import Path
        w=Path(tmp);exe=w/"audit.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"AuditSupports.cs")],check=True)
        for ix in selected:
            a=parents[ix]
            assert list(a)==parts[ix]["initial"]
            jobs=w/"jobs"
            with jobs.open("w",encoding="ascii") as f:
                for j,D in enumerate(combinations(a,loss)):
                    print(j,",".join(str(v) for v in a if v not in D),",".join(map(str,D)),file=f)
            ds=iter(combinations(a,loss));levels=Counter();done=survived=0
            with subprocess.Popen([str(exe),str(jobs),str(target)],stdout=subprocess.PIPE,text=True) as proc:
                for line in proc.stdout:
                    col=line.split()
                    if col[0]=="P":
                        D=next(ds);base=set(a)-set(D)
                        assert int(col[1])==done
                    elif col[0]=="F":
                        done+=1
                        for k,n in enumerate(map(int,col[1].split(","))):levels[k]+=n
                    else:
                        assert col[0]=="S"
                        add=tuple(map(int,col[1].split(","))) if len(col)==2 else ()
                        S=base.union(add)
                        key=sum(1<<v for v in S)
                        survived+=1
                        if key in states:continue
                        need=max(0,target-2*(len(S)-1))
                        assert need in (0,2)
                        points,edges=augmented_edges(S,need==2)
                        tree,_=exclusion_tree(points,edges)
                        states[key]=replay(key,tree,need==2)
                        print(json.dumps([hex(key),need,tree],separators=(",",":")),file=gz)
                assert proc.wait()==0
            frozen=parts[ix]
            assert {int(k):v for k,v in frozen["feasible_by_additions"].items()}==dict(levels)
            assert done==frozen["totals"]["families"] and survived==frozen["totals"].get("decisions",0)
            audits.append(dict(index=ix,completed_subsets=done,survivors=survived,feasible_by_additions=dict(levels)))
            if len(audits)%10==0:print("audited",ix,flush=True)
    report=dict(group=group,loss=loss,audits=audits,unique_final_supports=len(states),replayed_nodes=sum(states.values()),
                tree_sha256=sha256(volume.read_bytes()).hexdigest())
    (HERE/(stem+".json")).write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="ascii")
    print(len(audits),len(states),sum(states.values()),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("group")
    for k in ("loss","start","count"):ap.add_argument(k,type=int)
    main(**vars(ap.parse_args()))
