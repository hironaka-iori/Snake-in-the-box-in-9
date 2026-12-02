"""Join independently inherited terminal segments across a free internal bridge."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
MILESTONES=HERE.parents[1]
sys.path.insert(0,str(MILESTONES/"304-missing-windows/three"))
from free_bridge import name, old, origin, save, steps


def search(args):
    bank=MILESTONES.parent/"work/bank9.json"
    donors={i:r["vertex_sequence"] for i,r in enumerate(old.read(bank))}
    low=max(1,192-args.width-149)
    high=(192-args.width)//2
    first=max(low,args.first);last=min(high,args.last)
    assert first<=last and 1<=args.width<190
    out=HERE/f"width-{args.width}";out.mkdir(exist_ok=True)
    kernel=(MILESTONES/"301-arbitrary-cut-arms/Replay.cs").read_text(encoding="utf8")
    kernel=kernel.replace("class Replay {","partial class Replay {")
    bridge=MILESTONES/"304-missing-windows/three/Bridge.cs"
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"bridge.exe";src=w/"Replay.cs";dataset=w/"donors"
        src.write_text(kernel,encoding="utf8")
        dataset.write_text("".join(",".join(map(str,q))+"\n" for q in donors.values()),encoding="ascii")
        subprocess.run([old.CSC,"/nologo","/optimize+","/main:BridgeMain",f"/out:{exe}",src,bridge],check=True)
        subprocess.run(list(map(str,[exe,dataset,9,192,args.width,first,last,out])),check=True)
    rows=[];hits=[]
    for f in sorted(out.glob("*.txt")):
        vals=list(map(int,f.read_text().split()))
        keys=("short","long","short_shapes","long_shapes","extended","pairs","radial","coordinate","partial_maps","placements")
        row=dict(zip(keys,vals));rows.append(row)
        if row["placements"]:
            for raw in f.with_suffix(".txt.paths").read_text().splitlines():
                cut,key,vertices=raw.split();q=list(map(int,vertices.split(",")));old.valid(q,9)
                assert len(q)==193 and min(name(steps(q)),name(steps(q)[::-1]))==bytes(map(int,key))
                long=row["long"]; short=row["short"]
                record=dict(vertices=q,bridge_edges=args.width,short=short,long=long,
                            left_source=origin(q[:long+1],donors),right_source=origin(q[-short-1:],donors))
                hits.append(record);save(HERE.parent/"longer-snake.json",record)
    result=dict(target=192,donors=len(donors),bridge_edges=args.width,maximum_terminal_edges=149,
                permitted_short_interval=[low,high],all_cuts=[r["short"] for r in rows]==list(range(low,high+1)),
                counts={k:sum(r[k] for r in rows) for k in keys[4:]},cuts=rows,witnesses=hits,
                bank_sha256=sha256(bank.read_bytes()).hexdigest(),join_sha256=sha256(kernel.encode()).hexdigest(),
                bridge_sha256=sha256(bridge.read_bytes()).hexdigest())
    save(HERE/f"width-{args.width}.json",result)
    print(args.width,len(rows),result["all_cuts"],result["counts"],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("width",type=int);p.add_argument("--first",type=int,default=0);p.add_argument("--last",type=int,default=96)
    search(p.parse_args())
