"""Search for a 192-edge witness by joining full-cube arms extracted from 188- and 191-edge donors."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from descend import HERE as ROUND,load,old


def normal(q):
    labels={};out=bytearray()
    for x,y in zip(q,q[1:]):
        out.append(labels.setdefault(x^y,len(labels)))
    return bytes(out)


def vertices(word):
    q=[0]
    for axis in word:q.append(q[-1]^(1<<axis))
    return q


def donors(group):
    bank=old.read(ROUND.parents[1]/"work/bank9.json")
    if group=="exceptions":
        for i in (127,128):yield ["191",i],bank[i]["vertex_sequence"]
    elif group=="control":
        yield ["191",0],bank[0]["vertex_sequence"][:-1]
    elif group=="records":
        for i,r in enumerate(bank):yield ["191",i],r["vertex_sequence"]
    elif group=="returns":
        for p in sorted(ROUND.glob("level-*.json.gz")):
            if p.name=="level-1.json.gz":continue
            for i,r in enumerate(load(p)["paths"]):yield [p.name,i],r["path"]
    elif group=="parents":
        for i,r in enumerate(load(ROUND/"level-1.json.gz")["paths"]):yield ["level-1",i],r["path"]
    else:raise ValueError(group)


def arms(group,limit,length):
    table={}
    for name,q in donors(group):
        for i in range(len(q)-length):
            for rev in (False,True):
                segment=q[i:i+length+1]
                key=normal(segment[::-1] if rev else segment)
                table.setdefault(key,[name,i,rev])
                if limit and len(table)>=limit:return table
    return table


def main(a):
    left=arms(a.left,a.limit_left,a.length)
    same=a.left==a.right and a.limit_left==a.limit_right
    right=left if same else arms(a.right,a.limit_right,a.length)
    l=list(left);r=l if same else list(right)
    all_arms=l if same else l+r
    first=a.start;end=min(len(l),a.stop or len(l));j0=0 if same else len(l)
    assert 0<=first<end
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"arms.exe";src=w/"arms"
        subprocess.run([old.CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Join.cs"],check=True)
        with src.open("w",encoding="ascii") as f:
            for q in all_arms:print(",".join(map(str,vertices(q))),file=f)
        result=subprocess.check_output(list(map(str,[exe,src,first,end,j0,j0+len(r),"symmetric" if same else "all"])),text=True)
    report=dict(left=a.left,right=a.right,arm_edges=a.length,left_arms=len(l),right_arms=len(r),start=first,end=end,
                limits=[a.limit_left,a.limit_right])
    for line in result.splitlines():
        t=line.split()
        if t[0]=="PATH":
            i,j=map(int,t[1:3]);p=list(map(int,t[4].split(",")));old.valid(p,9);assert len(p)==2*a.length+1
            axes=list(map(int,t[3].split(",")))
            assert len(set(axes))==len(axes) and all(0<=x<9 for x in axes)
            placed=vertices([axes[x] for x in all_arms[j]])
            assert p==vertices(all_arms[i])[::-1]+placed[1:]
            report.update(witness=p,left_source=left[all_arms[i]],right_source=right[all_arms[j]],axes=t[3])
            if len(p)>=193:old.save(ROUND/"longer-snake.json",report)
        else:
            assert t[0] in ("DONE","STOP")
            report.update(complete=t[0]=="DONE",arm_pairs=int(t[1]),partial_permutations=int(t[2]))
    old.save(HERE/f"{a.left}-{a.limit_left}-{a.right}-{a.limit_right}-{first}-{end}-{a.length}.json",report)
    print({k:v for k,v in report.items() if k!="witness"},flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("left");p.add_argument("right")
    p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int)
    p.add_argument("--limit-left",type=int,default=0);p.add_argument("--limit-right",type=int,default=0)
    p.add_argument("--length",type=int,default=96)
    main(p.parse_args())
