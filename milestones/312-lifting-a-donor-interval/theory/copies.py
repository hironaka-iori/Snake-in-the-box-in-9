"""Decide two hidden coordinates, followed by an unrestricted change at one position."""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
LIFTS=HERE.parent/"lifts"
sys.path.insert(0,str(LIFTS))
from lift import CSC,inputs


def check(path,n):
    assert all(0<=v<1<<n for v in path)
    for i,v in enumerate(path):
        for j,u in enumerate(path[:i]):
            distance=(v^u).bit_count()
            assert (distance==1 if i-j==1 else distance>1), (j,i,u,v)
    return len(path)*(len(path)-1)//2


def example():
    base=[0]
    for j in [0,1,2,3,0,1,4,5,0,1,2,3,0,1]:base.append(base[-1]^(1<<j))
    def insert(bits):
        out=[];offset=0
        for i,v in enumerate(base):
            out.append(v^offset)
            if i%2==0 and bits[i//2] is not None:
                offset^=1<<bits[i//2];out.append(v^offset)
        return out
    donor=insert([None,6,6,6,6,6,6,None]);lift=insert([7,6,6,6,6,6,6,7])
    target=insert([7,6,6,7,6,7,6,7])
    assert lift==[donor[0]]+[v^128 for v in donor]+[donor[-1]]
    assert all((v^w) in (0,192) for v,w in zip(lift,target))
    def profile(p):return dict(sorted(collections.Counter((a^b).bit_length()-1 for a,b in zip(p,p[1:])).items()))
    assert max(profile(donor).values())==6 and max(profile(target).values())==4
    return dict(dimension=8,base=base,donor=donor,lift=lift,target=target,
                changed_positions=[i for i,(v,w) in enumerate(zip(target,lift)) if v!=w],
                donor_directions=profile(donor),target_directions=profile(target),
                checked_unordered_pairs={k:check(p,8) for k,p in [("base",base),("donor",donor),("lift",lift),("target",target)]})


def main(args):
    if args.bank=="control":
        control=example()
        (HERE/"strict-q8.json").write_text(json.dumps(control,indent=2)+"\n")
        n=8;paths=[control["donor"]]
    else:n,paths=inputs(args.bank)
    stop=min(args.stop,len(paths));bank=paths[args.start:stop]
    files=[LIFTS/"Lifts.cs",LIFTS/"Two.cs",HERE/"Copies.cs"]
    name=f"{args.bank}-{args.start}-{stop}-"+("star" if args.defects<0 else f"d{args.minimum}-{args.defects}")
    if args.exclude_stars:name+="-nonstar"
    with TemporaryDirectory() as tmp:
        t=Path(tmp);exe=t/"copies.exe";data=t/"donors";out=t/"wins";counts=t/"counts"
        data.write_text("\n".join(",".join(map(str,p)) for p in bank))
        subprocess.run([CSC,"/nologo","/optimize+","/main:CopiesRoot",f"/out:{exe}",*files],check=True)
        subprocess.run(list(map(str,[exe,data,n,out,counts,args.defects,args.bank,args.minimum,int(args.exclude_stars)])),check=True)
        wins=[]
        for line in out.read_text().splitlines():
            src,e,lo,hi,g,hole,literal=line.split()
            src,e,lo,hi,g,hole=map(int,(src,e,lo,hi,g,hole))
            path=list(map(int,literal.split(",")));p=bank[src];lift=p[:lo+1]+[v^e for v in p[lo:hi+1]]+p[hi:]
            assert len(lift)==len(path) and g.bit_count()==2
            assert all(i==hole or (v^w) in (0,g) for i,(v,w) in enumerate(zip(lift,path)))
            checked=check(path,n)
            row=dict(source=src+args.start,bit=e,interval=[lo,hi],hidden_axes=g,hole=hole,vertices=path,pairs_checked=checked)
            wins.append(row)
            if n==9 and len(path)>192:
                longer=HERE.parent/"longer-snake.json"
                if not longer.exists():longer.write_text(json.dumps(row,indent=2)+"\n")
        labels=["source","placements","charts","pure_wins","corner_wins","corner_attempts"]
        rows=[dict(zip(labels,map(int,line.split()))) for line in counts.read_text().splitlines()]
    for row in rows:row["source"]+=args.start
    assert len(rows)==len(bank) and sum(row["corner_wins"]+row["pure_wins"] for row in rows)==len(wins)
    total={k:sum(r[k] for r in rows) for k in labels[1:]}
    assert total["charts"]==total["placements"]*(1 if args.bank=="control" else n*(n-1)//2)
    if args.bank=="control":
        assert total["pure_wins"]==2
        short=next(x for x in wins if x["interval"]==[0,1])
        assert short["hole"]<0 and short["vertices"]!=[paths[0][0]]+[v^128 for v in paths[0][:2]]+paths[0][1:]
    output=dict(bank=args.bank,dimension=n,donors=[args.start,stop],minimum_defects=args.minimum,maximum_defects=args.defects,excluded_stars=args.exclude_stars,
                totals=total,rows=rows,witnesses=wins,source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
    (HERE/(name+".json")).write_text(json.dumps(output,separators=(",",":"))+"\n")
    print(name,total,"witnesses",len(wins),flush=True)


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("bank");a.add_argument("start",type=int);a.add_argument("stop",type=int)
    a.add_argument("--defects",type=int,default=-1);a.add_argument("--minimum",type=int,default=0);a.add_argument("--exclude-stars",action="store_true");main(a.parse_args())
