"""Reconstruct separated parts of a donor inside one mutable coordinate facet."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PREV=HERE.parent.parent/"297-bridge-48"
sys.path.insert(0,str(PREV))
from patch_audit import bank,read,valid

CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def cases(group,limit,seed,control_donor=None):
    archive=bank(group)
    catalogue=read(PREV/f"faces-{group}.json")
    audited=read(PREV/f"face-{group}-audit.json")["decisions"]
    target=192 if group=="archive" else 98
    excluded=set(map(int,read(PREV/"face-transfers-audit.json")["classes"])) if group=="archive" else set()
    cells=defaultdict(list)
    rng=random.Random(seed)
    for i,members in enumerate(catalogue):
        if group=="controls" and control_donor:
            member=next((m for m in members if m[0]==control_donor),None)
            if member is None:continue
        else:member=members[0]
        label,axis,outer=member
        dim,p=archive[label]
        status=audited.get(f"{i}-{target}",{}).get("status")
        if label=="q8-98" or i in excluded or status=="excluded":continue
        if group=="controls" and status!="witness":continue
        mutable=1-outer
        runs=0
        for j,v in enumerate(p):
            if (v>>axis)&1==mutable and (not j or (p[j-1]>>axis)&1==outer):runs+=1
        tips=sum((v>>axis)&1==mutable for v in (p[0],p[-1]))
        entry=dict(id=i,group=group,donor=label,dimension=dim,axis=axis,mutable_face=mutable,
                   target=target,mutable_runs=runs,original_mutable_endpoints=tips)
        cells[(tips,min(3,runs//6))].append((len(members)+rng.random()*4,entry,p))
    ranked=[sorted(rows,key=lambda row:-row[0]) for _,rows in sorted(cells.items(),reverse=True)]
    selected=[]
    for k in range(max(map(len,ranked),default=0)):
        for bucket in ranked:
            if k<len(bucket):
                _,entry,p=bucket[k]
                selected.append((entry,p))
                if len(selected)==limit:return selected
    return selected[:limit]


def inspect(row,reference,path,removed,base):
    valid(path,row["dimension"])
    axis,side=row["axis"],row["mutable_face"]
    base=base or reference
    valid(base,row["dimension"])
    outside={v for v in reference if (v>>axis)&1!=side}
    assert {v for v in path if (v>>axis)&1!=side}==outside=={v for v in base if (v>>axis)&1!=side}
    assert all(0<=i<len(base) and (base[i]>>axis)&1==side for i in removed)
    assert {v for i,v in enumerate(base) if i not in removed}<=set(path)
    delta=set(path)^set(reference)
    varying=[a for a in range(row["dimension"]) if len({(v>>a)&1 for v in delta})==2]
    out=dict(edges=len(path)-1,path=path,added=sorted(set(path)-set(reference)),
             removed=sorted(set(reference)-set(path)),varying_coordinates=varying)
    if removed:out["released_indices"]=sorted(removed)
    if base!=reference:out["base"]=base
    return out


def ints(s):
    return [] if s=="-" else list(map(int,s.split(",")))


def main(args):
    source=HERE/"reconnect.cs"
    groups=("controls","archive") if args.group=="both" else (args.group,)
    output=HERE/args.output
    with TemporaryDirectory(prefix="snake298-reconnect-") as tmp:
        work=Path(tmp)
        exe=work/"reconnect.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+","/out:"+str(exe),str(source)],check=True)
        for group in groups:
            items=cases(group,args.controls if group=="controls" else args.archive,args.seed,args.control_donor)
            entries={r["id"]:(r,p) for r,p in items}
            inp=work/"input.txt"
            inp.write_text("\n".join("|".join(map(str,[r["id"],r["dimension"],r["axis"],r["mutable_face"],
                          r["target"],",".join(map(str,p))])) for r,p in items)+"\n",encoding="ascii")
            if not items:continue
            cmd=[exe,inp,work/"native.txt",args.rounds,args.nodes,args.joins,args.keep,args.seed]
            with subprocess.Popen(list(map(str,cmd)),stdout=subprocess.PIPE,text=True) as process:
                for line in process.stdout:
                    case,plans,n,j,variants,w,b,wm,bm,wb,bb=line.rstrip().split("|")
                    entry,p=entries[int(case)]
                    best=inspect(entry,p,ints(w),set(ints(wm)),ints(wb))
                    alternative=inspect(entry,p,ints(b),set(ints(bm)),ints(bb)) if b!="-" else None
                    if alternative:assert alternative["added"] or alternative["removed"]
                    row=dict(**entry,settings=vars(args),source_sha256=sha256(source.read_bytes()).hexdigest(),
                             plans=int(plans),connector_nodes=int(n),assembly_nodes=int(j),improvements=int(variants),
                             best=best,alternative=alternative)
                    with output.open("a",encoding="utf8") as f:print(json.dumps(row,separators=(",",":")),file=f)
                    print(group,case,entry["donor"],best["edges"],alternative["edges"] if alternative else None,
                          int(n),flush=True)
                if process.wait():raise RuntimeError("Native component reconstruction failed")


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--group",choices=["controls","archive","both"],default="both")
    ap.add_argument("--controls",type=int,default=5)
    ap.add_argument("--control-donor")
    ap.add_argument("--archive",type=int,default=10)
    ap.add_argument("--rounds",type=int,default=42)
    ap.add_argument("--nodes",type=int,default=220)
    ap.add_argument("--joins",type=int,default=1200)
    ap.add_argument("--keep",type=int,default=14)
    ap.add_argument("--seed",type=int,default=298)
    ap.add_argument("--output",default="reconnection.jsonl")
    main(ap.parse_args())
