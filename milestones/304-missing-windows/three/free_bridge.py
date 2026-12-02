"""Join any two archive segments with a freely placed bridge in the full cube."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PREV=HERE.parents[1]/"301-arbitrary-cut-arms"
sys.path.insert(0,str(PREV))
from cuts import old, save, name


def steps(q):
    return bytes((x^y).bit_length()-1 for x,y in zip(q,q[1:]))


def origin(segment,donors):
    target=name(steps(segment))
    for i,q in donors.items():
        for j in range(len(q)-len(segment)+1):
            w=steps(q[j:j+len(segment)])
            for rev,t in ((False,w),(True,w[::-1])):
                if name(t)==target:return [i,j,rev]
    raise ValueError("No archived origin for this part of the construction")


def run(a):
    if a.group=="records":
        bank=HERE.parents[2]/"work/bank9.json"
        donors={i:r["vertex_sequence"] for i,r in enumerate(old.read(bank))}
        dim,target,max_arm=9,192,153
    else:
        bank=HERE.parents[1]/"248-rooted-arm-capacity/parents.json"
        donors={r["donor_index"]:r["path"] for r in old.read(bank)["rows"] if r["edges"]==96 and r["donor_index"] not in (15,16,17)}
        dim,target,max_arm=8,98,96
    low=max(1,target-a.width-max_arm);high=(target-a.width)//2
    start=max(a.start,low);end=min(a.stop,high);assert start<=end
    dest=HERE/f"{a.group}-{a.width}";dest.mkdir(exist_ok=True)
    code=(PREV/"Replay.cs").read_text(encoding="utf8").replace("class Replay {","partial class Replay {")
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"bridge.exe";src=w/"Replay.cs"
        src.write_text(code,encoding="utf8")
        bankfile=w/"donors";bankfile.write_text("".join(",".join(map(str,q))+"\n" for q in donors.values()),encoding="ascii")
        subprocess.run([old.CSC,"/nologo","/optimize+","/main:BridgeMain",f"/out:{exe}",src,HERE/"Bridge.cs"],check=True)
        subprocess.run(list(map(str,[exe,bankfile,dim,target,a.width,start,end,dest])),check=True)
    rows=[];images={}
    for f in sorted(dest.glob("*.txt")):
        short,long,ns,nl,nb,pairs,shell,coord,nodes,placements=map(int,f.read_text().split())
        rows.append(dict(short=short,long=long,short_shapes=ns,long_shapes=nl,extended_shapes=nb,pairs=pairs,
                         radial_survivors=shell,coordinate_survivors=coord,partial_maps=nodes,placements=placements))
        if not placements:continue
        for line in f.with_suffix(".txt.paths").read_text().splitlines():
            cut,word,raw=line.split();q=list(map(int,raw.split(",")));old.valid(q,dim)
            assert len(q)==target+1 and short==int(cut)
            key=min(name(steps(q)),name(steps(q)[::-1]));assert key==bytes(map(int,word))
            # The native path traverses the long donor backwards, then the bridge, then the short donor.
            source_left=origin(q[:long+1],donors);source_right=origin(q[long+a.width:],donors)
            record=dict(cut=short,bridge_width=a.width,left_donor=source_left,right_donor=source_right,
                        bridge=q[long:long+a.width+1],vertices=q)
            images.setdefault(word,record)
            if dim==9:save(HERE.parent/"longer-snake.json",record)
    summary=dict(group=a.group,dimension=dim,target=target,width=a.width,
                 split_range=[low,high],all_splits_processed=[r["short"] for r in rows]==list(range(low,high+1)),
                 total_pairs=sum(r["pairs"] for r in rows),positive_cuts=[r["short"] for r in rows if r["placements"]],
                 donor_sha256=sha256(bank.read_bytes()).hexdigest(),permutation_source_sha256=sha256(code.encode()).hexdigest(),
                 growth_source_sha256=sha256((HERE/"Bridge.cs").read_bytes()).hexdigest(),images=list(images.values()),cuts=rows)
    save(HERE/f"{a.group}-{a.width}.json",summary)
    print(a.group,a.width,len(rows),summary["total_pairs"],"positive cuts",summary["positive_cuts"],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("group",choices=["records","q8"])
    p.add_argument("width",type=int,choices=[1,2]);p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int,default=96)
    run(p.parse_args())
