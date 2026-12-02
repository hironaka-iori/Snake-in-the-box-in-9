"""Reconstruct an archived 191 through an exactly maximal gap in a single 190 donor."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from calibrate import load_190
from bridge_inputs import HERE,MILESTONES,old,save,name,steps,origin
from tight import once


def run(width):
    control=json.loads((HERE/"positive-controls.json").read_bytes())[str(width)]
    source=control["donor"];q=control["vertices"];least=control["cut"]
    donors,fp=load_190();selected=donors[source]
    # Use the production kernel transformation verbatim. In the control,
    # exhaust one whole split and compare two radial counts independently.
    kernel=(MILESTONES/"301-arbitrary-cut-arms/Replay.cs").read_text(encoding="utf8")
    kernel=once(kernel,"class Replay {","partial class Replay {")
    kernel=once(kernel,"public bool Fits(Bands room){",
                "public int At(int d){return d==9?last:(int)((low>>(8*(d-1)))&255UL);}\n        public bool Fits(Bands room){")
    kernel=once(kernel,"if(depth==b.rank){","if(depth==b.rank){\n            if(ExtraFresh(b,used)){++rightExtensionPrunes;return;}")
    kernel=once(kernel,"if(b.occupied[2*y].Fits","if(!(z==centralAxis && (archivedPreceding&(1<<y))!=0) && b.occupied[2*y].Fits")
    solver=(HERE/"Tight.cs").read_text(encoding="utf8")
    solver=once(solver,"target=192;","target=191;")
    solver=once(solver,"static long allPairs,","static long independentRadial;\n    static long allPairs,")
    solver=once(solver,"allPairs+=shorter.Length;",
        "allPairs+=shorter.Length;\n            foreach(Arm b in shorter)if(longer.demand.Fits(b.room) && b.demand.Fits(longer.room))++independentRadial;")
    solver=solver.replace("if(placements!=0)return;","").replace("if(placements>0)break;","")
    solver=once(solver,"if(pairs!=radialIndexSurvivors","if(independentRadial!=radialIndexSurvivors || pairs!=radialIndexSurvivors")
    with TemporaryDirectory() as tmp:
        w=Path(tmp);a=w/"Replay.cs";b=w/"Tight.cs";exe=w/"positive.exe";bank=w/"bank"
        a.write_text(kernel,encoding="utf8");b.write_text(solver,encoding="utf8")
        bank.write_text(",".join(map(str,selected))+"\n",encoding="ascii")
        subprocess.run([old.CSC,"/nologo","/optimize+","/main:TightEntry",f"/out:{exe}",a,b],check=True)
        subprocess.run(list(map(str,[exe,bank,width,least,least,w])),check=True)
        stat=w/f"{least:02d}.txt";counts=list(map(int,stat.read_text().split()))
        records=[]
        for line in stat.with_suffix(".txt.paths").read_text().splitlines():
            cut,key,raw=line.split();path=list(map(int,raw.split(",")))
            old.valid(path,9);witness=steps(path)
            assert min(name(witness),name(witness[::-1]))==bytes(map(int,key))
            assert len(path)==192
            long=191-width-least
            records.append(dict(vertices=path,key=key,long_origin=origin(path[:long+1],{source:selected}),
                                short_origin=origin(path[-least-1:],{source:selected})))
    expected=min(name(steps(q)),name(steps(q)[::-1]))
    assert any(bytes(map(int,r["key"]))==expected for r in records)
    save(HERE/f"positive-{width}.json",dict(known_target=control["target"],source190=source,short=least,
         gap=width,csv_sha256=fp,counts=counts,independent_scalar_radial=counts[6],paths=records,
         production_kernel_sha256=sha256(kernel.encode()).hexdigest(),control_solver_sha256=sha256(solver.encode()).hexdigest()))
    print("positive gap",width,"target",control["target"],"source",source,"pairs",counts[5],
          "radial",counts[6],"placements",counts[9],"shapes",len(records),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("width",type=int)
    run(p.parse_args().width)
