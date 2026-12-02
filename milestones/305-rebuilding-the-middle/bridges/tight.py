"""Search exact terminal gaps after excluding extension at both archive ends."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from bridge_inputs import HERE,MILESTONES,old,save,origin,steps,name


def once(source,before,after):
    assert source.count(before)==1
    return source.replace(before,after)


def run(a):
    bank=MILESTONES.parent/"work/bank9.json"
    donors={i:r["vertex_sequence"] for i,r in enumerate(old.read(bank))}
    low=max(1,192-a.width-149);high=(192-a.width)//2
    first=max(a.first,low);last=min(a.last,high);assert first<=last
    dest=HERE/f"tight-{a.width}";dest.mkdir(exist_ok=True)
    source=(MILESTONES/"301-arbitrary-cut-arms/Replay.cs").read_text(encoding="utf8")
    source=once(source,"class Replay {","partial class Replay {")
    source=once(source,"public bool Fits(Bands room){",
        "public int At(int d){return d==9?last:(int)((low>>(8*(d-1)))&255UL);}\n        public bool Fits(Bands room){")
    source=once(source,"if(depth==b.rank){","if(depth==b.rank){\n            if(ExtraFresh(b,used)){++rightExtensionPrunes;return;}")
    source=once(source,"if(b.occupied[2*y].Fits","if(!(z==centralAxis && (archivedPreceding&(1<<y))!=0) && b.occupied[2*y].Fits")
    impl=HERE/"Tight.cs"
    with TemporaryDirectory() as temp:
        w=Path(temp);src=w/"Replay.cs";exe=w/"tight.exe";data=w/"bank"
        src.write_text(source,encoding="utf8")
        data.write_text("".join(",".join(map(str,q))+"\n" for q in donors.values()),encoding="ascii")
        subprocess.run([old.CSC,"/nologo","/optimize+","/main:TightEntry",f"/out:{exe}",src,impl],check=True)
        subprocess.run(list(map(str,[exe,data,a.width,first,last,dest])),check=True)
    keys=("short","long","short_shapes","long_shapes","extended","pairs","radial","coordinate","partial_maps","placements","fresh_axis_prunes")
    rows=[];hits=[]
    for f in sorted(dest.glob("*.txt")):
        vals=list(map(int,f.read_text().split()));assert len(vals)==len(keys)
        row=dict(zip(keys,vals));rows.append(row)
        if row["placements"]==0:continue
        for line in f.with_suffix(".txt.paths").read_text().splitlines():
            cut,key,points=line.split();q=list(map(int,points.split(",")))
            old.valid(q,9);assert len(q)==193
            assert min(name(steps(q)),name(steps(q)[::-1]))==bytes(map(int,key))
            left=origin(q[:row["long"]+1],donors);right=origin(q[-row["short"]-1:],donors)
            hit=dict(vertices=q,bridge_edges=a.width,short=row["short"],long=row["long"],left_source=left,right_source=right)
            hits.append(hit);save(HERE.parent/"longer-snake.json",hit)
    result=dict(target=192,donors=len(donors),maximum_terminal_edges=149,exact_gap=a.width,
                permitted_short_interval=[low,high],all_cuts=[r["short"] for r in rows]==list(range(low,high+1)),
                counts={k:sum(r[k] for r in rows) for k in keys[4:]},cuts=rows,witnesses=hits,
                bank_sha256=sha256(bank.read_bytes()).hexdigest(),kernel_sha256=sha256(source.encode()).hexdigest(),
                bridge_sha256=sha256(impl.read_bytes()).hexdigest())
    save(HERE/f"tight-{a.width}.json",result)
    print(a.width,len(rows),result["all_cuts"],result["counts"],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("width",type=int)
    p.add_argument("--first",type=int,default=0);p.add_argument("--last",type=int,default=96)
    run(p.parse_args())
