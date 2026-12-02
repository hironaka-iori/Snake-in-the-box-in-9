"""Enumerate a locally inherited middle and extend either end freely in Q9."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREVIOUS = HERE.parent / "300-recutting-188/arms"
CSC = Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def normal(steps):
    table = {}
    return "".join(str(table.setdefault(axis, len(table))) for axis in steps)


def validate(word):
    vertices = [0]
    for axis in word:
        vertices.append(vertices[-1] ^ (1 << int(axis)))
    assert all(0 <= int(axis) < 9 for axis in word)
    assert len(set(vertices)) == len(vertices)
    positions = {v: i for i, v in enumerate(vertices)}
    for i, v in enumerate(vertices):
        assert all(abs(i - positions.get(v ^ (1 << a), i)) <= 1 for a in range(9))
    return vertices


def calculate(args):
    donors = [r["vertex_sequence"] for r in json.loads((ROOT/"work/bank9.json").read_bytes())]
    directed = [normal([v ^ w for v,w in zip(p,p[1:])]) for p in donors]
    known = {min(w,normal(w[::-1])) for w in directed}
    windows = {normal(w[j:j+args.k]) for a in directed for w in (a,a[::-1])
               for j in range(len(w)-args.k+1)}
    base = (PREVIOUS/"independent_words.cs").read_text()
    # Keep the complete predecessor-distance automaton and ordered-cube search.
    # Connect its leaf directly to the independent unrestricted extension code.
    before = "if(depth==limit) return;"
    assert base.count(before)==1
    base = base.replace(before, "if(depth==limit) { Tail.Core(edge,depth); return; }")
    base = base.replace("foreach(State st in states.Values)Start(st);",
                        "Tail.Initialise(args); foreach(State st in states.Values) { Start(st); if(Tail.Finished)break; } Tail.Close();")
    base = base.replace("++count[depth];", "if(Tail.Finished)return; ++count[depth];")
    name = f"k{args.k}-middle{args.middle}-left{args.left}-budget{args.budget}"
    if args.balanced:name+="-centred"
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder/"Core.cs").write_text(base)
        (folder/"bank").write_text("".join(",".join(map(str,p))+"\n" for p in donors))
        exe = folder/"arms.exe"
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",folder/"Core.cs",HERE/"Tail.cs"],check=True)
        native = [exe,folder/"bank",args.k,args.middle,folder/"cores",folder/"tails",
                  args.left,args.budget,"balanced" if args.balanced else "all"]
        subprocess.run(list(map(str,native)),check=True)
        core_counts = (folder/"cores").read_text().splitlines()
        result = dict(k=args.k,middle_edges=args.middle,max_left=args.left,node_limit=args.budget,
                      archived_donors=len(donors),catalogue_words=len(windows),sources={},centred=args.balanced,
                      archive_191=[],new_paths=[],placements={},levels={})
        for line in (folder/"tails").read_text().splitlines():
            t=line.split()
            if t[0]=="PATH":
                n,left=int(t[1]),int(t[2]);w=t[3]
                assert len(w)==n
                q=validate(w)
                core=w[left:left+args.middle]
                assert len(core)==args.middle and all(normal(core[i:i+args.k]) in windows for i in range(len(core)-args.k+1))
                key=min(normal(w),normal(w[::-1]))
                if key in known:result["archive_191"].append(key)
                else:
                    row=dict(edges=n,core_start=left,vertices=q,steps=w)
                    result["new_paths"].append(row)
                    if n>=192:(HERE/"longer-snake.json").write_text(json.dumps(row)+"\n")
            elif t[0]=="SPLIT":
                result["placements"][t[1]]=list(map(int,t[2:]))
            elif t[0]=="LEVEL":result["levels"][t[1]]=int(t[2])
            else:
                assert t[0]=="TOTAL"
                result.update(directed_cores=int(t[1]),expanded_cores=int(t[2]),free_visits=int(t[3]),
                              complete=t[4]=="complete")
        result["directed_prefix_counts"]=list(map(int,core_counts[2].split()[1].split(",")))
    for src in (PREVIOUS/"independent_words.cs",HERE/"Tail.cs"):
        result["sources"][src.name]=hashlib.sha256(src.read_bytes()).hexdigest()
    assert len(set(result["archive_191"]))==len(result["archive_191"])
    (HERE/(name+".json")).write_text(json.dumps(result,separators=(",",":"))+"\n")
    print(name,result["complete"],result["directed_cores"],result["expanded_cores"],result["free_visits"],
          len(result["archive_191"]),[r["edges"] for r in result["new_paths"]][:8],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("k",type=int);p.add_argument("middle",type=int)
    p.add_argument("--balanced",action="store_true")
    p.add_argument("--left",type=int,default=192);p.add_argument("--budget",type=int,default=0)
    a=p.parse_args()
    assert 2<=a.k<=a.middle<=190 and 0<=a.left<=192 and a.budget>=0
    calculate(a)
