"""Enumerate one longer replacement with its two original tips and exterior."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
import io
from itertools import permutations
import json
from math import comb, factorial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
MILESTONES=HERE.parents[1]
ROOT=MILESTONES.parent
CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def valid(q,n):
    index={v:i for i,v in enumerate(q)}
    return len(index)==len(q) and all(0<=v<1<<n for v in q) and all(
        (u^v).bit_count()==1 for u,v in zip(q,q[1:])) and all(
        abs(i-index.get(v^(1<<j),i))<=1 for i,v in enumerate(q) for j in range(n))


def shape(q):
    w=[x^y for x,y in zip(q,q[1:])]
    def norm(seq):
        t={};return tuple(t.setdefault(v,len(t)) for v in seq)
    return min(norm(w),norm(reversed(w)))


def shortcut(q,n):
    # Preserve the literal exterior, and try all shortest replacements
    # for a short block having exactly two more edges than the tip distance.
    for d in range(2,6):
        for i in range(len(q)-(d+2)):
            x=q[i];y=q[i+d+2];different=[1<<j for j in range(n) if (x^y)>>j&1]
            if len(different)!=d:continue
            for steps in permutations(different):
                p=[x]
                for step in steps:p.append(p[-1]^step)
                donor=q[:i]+p+q[i+d+3:]
                if valid(donor,n):return donor,i,d,q[i:i+d+3]
    return None


def donors(group):
    if group=="q9":
        with ZipFile(ROOT/"work/record_snakes.csv.zip") as f:
            rows=csv.DictReader(io.StringIO(f.read("snakes_dim9_190.csv").decode()))
            return 9,[list(map(int,r["vertices"].split())) for r in rows],None
    if group=="q8":
        parents=json.loads((MILESTONES/"248-rooted-arm-capacity/parents.json").read_bytes())
        return 8,[r["path"] for r in parents["rows"] if r["edges"]==96],None
    if group=="control8":
        n=8; candidates=[json.loads((MILESTONES/"304-missing-windows/three/q8-98-construction.json").read_bytes())["vertices"]]
    else:
        n=9;candidates=[r["vertex_sequence"] for r in json.loads((ROOT/"work/bank9.json").read_bytes())]
    for i,q in enumerate(candidates):
        short=shortcut(q,n)
        if short:
            p,start,d,block=short
            return n,[p],dict(archive_source=i,original_length=len(q)-1,donor=p,original=q,
                              start=start,shortcut_length=d,longer_block=block)
    raise ValueError("No eligible shortcut")


def formula_controls():
    examples=[]
    for n in (8,9):
        for d in range(2,6):
            end=(1<<d)-1; wanted=d+2;hits=Counter()
            def extend(q):
                v=q[-1];r=wanted+1-len(q)
                if (v^end).bit_count()>r:return
                if r==0:
                    assert v==end
                    steps=Counter(x^y for x,y in zip(q,q[1:]))
                    hits["triple" if 3 in steps.values() else "pair"]+=1
                    return
                for j in range(n):
                    w=v^(1<<j)
                    if w not in q and all((u^w).bit_count()>1 for u in q[:-1]):extend(q+[w])
            extend([0])
            pair=factorial(d)*(n-d)*comb(d,2)
            triple=factorial(d)*comb(d-2,3)
            assert (pair,triple)==(hits["pair"],hits["triple"])
            examples.append(dict(dimension=n,distance=d,two_occurrences=pair,three_occurrences=triple))
    return examples


def main(a):
    if a.group=="formula":
        f=HERE/"formula-controls.json"
        result=formula_controls()
        f.write_text(json.dumps(result,indent=2)+"\n")
        print(result);return
    n,bank,control=donors(a.group)
    assert all(valid(q,n) for q in bank)
    low,high=(control["shortcut_length"],)*2 if control else (a.low,a.high)
    source=(HERE/"Fixed.cs").read_bytes(); outcomes={};positive=[];unresolved=[]
    inp="".join(",".join(map(str,q))+"\n" for q in bank)
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"fixed.exe";(w/"paths").write_text(inp,encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Fixed.cs"],check=True)
        subprocess.run(list(map(str,[exe,w/"paths",n,low,high,a.limit,a.mode,w/"result"])),check=True)
        for line in (w/"result").read_text().splitlines():
            tag,*fields=line.split()
            if tag=="PATH":
                t,i,h=map(int,fields[:3]);p=list(map(int,fields[3].split(",")));q=bank[t]
                assert len(p)==len(q)+2 and p[:i+1]==q[:i+1] and p[i+h+2:]==q[i+h:] and valid(p,n)
                record=dict(donor=t,offset=i,removed_edges=h,added_edges=h+2,path=p)
                positive.append(record)
                if n==9 and len(p)>=193:(HERE.parent/"longer-snake.json").write_text(json.dumps(record)+"\n")
            elif tag=="OPEN":unresolved.append(list(map(int,fields)))
            else:
                assert tag=="COUNT";h,q,c,z,o,hits=map(int,fields)
                outcomes[h]=dict(cuts=q,connected=c,states=z,unresolved=o,positive_cuts=hits)
    if control:
        t=control["start"];d=control["shortcut_length"]
        assert any(row["offset"]==t and row["removed_edges"]==d for row in positive)
    report=dict(dimension=n,group=a.group,mode=a.mode,range=[low,high],limit_per_cut=a.limit,donors=len(bank),
                input_sha256=sha256(inp.encode()).hexdigest(),source_sha256=sha256(source).hexdigest(),
                by_length=outcomes,unresolved=unresolved,positive=positive,control=control)
    name=f"{a.group}-{a.mode}-{low}-{high}-{a.limit}.json"
    (HERE/name).write_text(json.dumps(report,separators=(",",":"))+"\n")
    print(name,len(bank),"cuts",sum(r["cuts"] for r in outcomes.values()),"states",sum(r["states"] for r in outcomes.values()),
          "positive",len(positive),"unresolved",len(unresolved),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("group",choices=["q8","q9","control8","control9","formula"])
    p.add_argument("low",type=int,nargs="?",default=2);p.add_argument("high",type=int,nargs="?",default=9)
    p.add_argument("--mode",choices=["all","geodesic"],default="all")
    p.add_argument("--limit",type=int,default=1000000)
    main(p.parse_args())
