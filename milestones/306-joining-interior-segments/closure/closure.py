"""Breadth-first closure of three-coordinate redrawing and free regrowth."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
PRIOR=ROUND.parent/"300-recutting-188"
sys.path.insert(0,str(ROUND/"colour"))
from colour import key,project,CSC
sys.path.insert(0,str(ROUND/"parity"))
from seedpaths import facet_bank,archive_windows
sys.path.insert(0,str(ROUND.parent/"305-rebuilding-the-middle"/"construct"))
from assemble import bank,verify

def read(p):
    if p.suffix==".gz":
        with gzip.open(p,"rt",encoding="ascii") as f:return json.load(f)
    return json.loads(p.read_bytes())

def save(p,data):
    raw=(json.dumps(data,separators=(",",":"))+"\n").encode("ascii")
    tmp=p.with_suffix(".pending")
    tmp.write_bytes(gzip.compress(raw,compresslevel=5,mtime=0) if p.suffix==".gz" else raw)
    tmp.replace(p)

def starting():
    src={key(p):(label,p) for label,p in facet_bank("facet189").items()}
    def add(label,q):
        if len(q)==190:src.setdefault(key(q),(label,q))
    for f in sorted(PRIOR.glob("level-*.json.gz")):
        if f.name=="level-1.json.gz":continue
        for i,row in enumerate(read(f)["paths"]):add(f"300/{f.name}:{i}",row["path"])
    for z in ("joins","closure"):
        f=PRIOR/"tips"/(z+"-witnesses.jsonl.gz")
        with gzip.open(f,"rt",encoding="ascii") as input:
            for i,line in enumerate(input):add(f"300/tips/{f.name}:{i}",json.loads(line)["path"])
    for i,row in enumerate(read(PRIOR/"bridges-10.json")["paths"]):add(f"300/bridges-10.json:{i}",row["path"])
    windows=archive_windows(189)
    assert len(src)==3422 and len(windows)==1794 and windows<=src.keys()
    ordered=sorted(src.items())
    return [v[1] for k,v in ordered],[v[0] for k,v in ordered]

def sources():
    c=ROUND/"colour"
    base=(c/"Colour.cs").read_text()
    assert base.count("if(depth==classes)return true;")==1
    base=base.replace("class Colour {","partial class Colour {").replace("if(depth==classes)return true;","if(depth==classes)return Regrow();")
    grow=(c/"ColourGrow.cs").read_text().replace("new long[3]","new long[4]").replace("target-2","target-3")
    return base,grow

def native(exe,w,donors,keys,lo,hi):
    (w/"input").write_text("".join(",".join(map(str,q))+"\n" for q in donors[lo:hi]),encoding="ascii")
    (w/"refs").write_text("".join("".join(map(str,k))+"\n" for k in sorted(keys)),encoding="ascii")
    # Exhaust every chart. The native counter is bounded by the signed integer range.
    subprocess.run(list(map(str,[exe,w/"input",9,2147483646,168,192,0,hi-lo,1,w/"refs",w/"out"])),check=True)
    additions=[];rows=[]
    for line in (w/"out").read_text().splitlines():
        tag,*v=line.split()
        if tag=="ROW":
            row=list(map(int,v[:8]))+[list(map(int,t.split(","))) for t in v[8:]]
            rows.append(row);continue
        assert tag=="PATH"
        ix,mask,offset,left,right=map(int,v[:5]);q=list(map(int,v[5].split(",")))
        if key(q) not in keys:additions.append(dict(source=lo+ix,axes=mask,offset=offset,free=[left,right],vertices=q))
    last=rows[-1];hits=sum(len(a["vertices"])==193 for a in additions)
    if not hits:assert len(rows)==hi-lo and last[1]==(hi-lo)*84*22 and last[6]==0
    assert [sum(len(a["vertices"])==i+1 for a in additions) for i in range(189,193)]==last[-1]
    return dict(start=lo,stop=hi,rows=rows,additions=additions)

def main(args):
    base,grow=sources();source_sha={n:sha256(v.encode()).hexdigest() for n,v in (("colour",base),("regrowth",grow))}
    donors,labels=starting();seed_count=len(donors);initial=set(map(key,donors));seen=set(initial);high=set()
    archive={key(q):name for name,q in bank("all")[2].items()}
    new_parents=[];highs=[];phases=[];cursor=0;phase=0;hit=False
    blocks=HERE/"blocks";blocks.mkdir(exist_ok=True)
    save(HERE/"seeds.json.gz",dict(order="lexicographic canonical transition word",labels=labels,
        sequence_sha256=sha256(b"".join(key(q) for q in donors)).hexdigest()))
    with TemporaryDirectory() as temp:
        w=Path(temp);exe=w/"close.exe"
        (w/"Base.cs").write_text(base,encoding="ascii");(w/"Grow.cs").write_text(grow,encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+","/main:GrowEntry",f"/out:{exe}",w/"Base.cs",w/"Grow.cs"],check=True)
        while cursor<len(donors) and not hit:
            stop=len(donors);before=cursor;batches=[]
            while cursor<stop and not hit:
                end=min(stop,cursor+args.block)
                file=blocks/f"g{phase:03d}-{cursor:06d}-{end:06d}.json.gz"
                if file.exists():block=read(file);assert block["source_sha256"]==source_sha
                else:
                    block=native(exe,w,donors,seen|high,cursor,end)
                    block["source_sha256"]=source_sha
                    save(file,block)
                assert (block["start"],block["stop"])==(cursor,end)
                last=block["rows"][-1]
                counts=Counter()
                for i,r in enumerate(block["additions"]):
                    q=r["vertices"];verify(q,9);k=key(q);l,t=r["free"]
                    j=r["offset"];a=r["axes"];p=donors[r["source"]]
                    assert cursor<=r["source"]<end and a.bit_count()==3 and 0<=j<22
                    assert l>=0 and t>=0 and len(q)==l+169+t and 189<=len(q)-1<=192
                    assert project(q[l:l+169],a,9)==project(p[j:j+169],a,9)
                    where=dict(block=file.name,row=i)
                    if len(q)==190:
                        if k in seen:continue
                        seen.add(k);donors.append(q);new_parents.append(dict(index=len(donors)-1,**where,source=r["source"]))
                    else:
                        assert k not in high
                        high.add(k);highs.append(dict(edges=len(q)-1,archive=archive.get(k),**where))
                        if len(q)==193:
                            hit=True;save(ROUND/"longer-snake.json",dict(**r,source_index=r["source"],**where))
                        for offset in range(len(q)-189):
                            z=q[offset:offset+190];zk=key(z)
                            if zk in seen:continue
                            seen.add(zk);donors.append(z);new_parents.append(dict(index=len(donors)-1,**where,source=r["source"],trim=offset))
                    counts[len(q)-1]+=1
                batches.append(dict(file=file.name,counts=dict(counts),native_totals=last[1:]))
                cursor=end
                print(phase,cursor,"of",stop,"queue",len(donors),"distinct at 190+",len(high),flush=True)
            phases.append(dict(generation=phase,start=before,stop=cursor,new189=len(donors)-stop,blocks=batches))
            save(HERE/"closure.json",dict(core=168,initial=seed_count,current189=len(donors),searched=cursor,closed=not hit and cursor==len(donors),
                found192=hit,source_sha256=source_sha,phases=phases,new189=new_parents,high=highs))
            phase+=1
    print("Closed",not hit and cursor==len(donors),len(donors),Counter((z["edges"],z["archive"] is not None) for z in highs),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--block",type=int,default=240)
    main(p.parse_args())
