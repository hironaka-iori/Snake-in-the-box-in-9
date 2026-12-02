"""Join 190- and 191-edge donor subpaths in every relative cube placement."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from calibrate import load_190,placement
from bridge_inputs import HERE,MILESTONES,name,old,origin,save,steps
from tight import once


def run(a):
    rows=old.read(MILESTONES.parent/"work/bank9.json")
    shorter,csv_hash=load_190()
    donors={i:r["vertex_sequence"] for i,r in enumerate(rows)}
    donors.update({131+j:q for j,q in enumerate(shorter)})
    assert len(donors)==1173 and 33<=a.cut<=96
    source=(MILESTONES/"301-arbitrary-cut-arms/Replay.cs").read_text(encoding="utf8")
    source=once(source,"class Replay {","partial class Replay {")
    source=once(source,"public bool Fits(Bands room){",
                "public int At(int d){return d==9?last:(int)((low>>(8*(d-1)))&255UL);}\n        public bool Fits(Bands room){")
    index=(HERE/"Tight.cs").read_text(encoding="utf8")
    index=once(index,"allPairs+=shorter.Length;","allPairs+=maxShort;")
    index=once(index,"++radialIndexSurvivors;archivedPreceding=",
                    "if(index>=maxShort)return;\n                    ++radialIndexSurvivors;archivedPreceding=")
    out=HERE/f"whole-{a.cut}-{a.block}";out.mkdir(exist_ok=True)
    impl=HERE/"Whole.cs"
    with TemporaryDirectory() as tmp:
        w=Path(tmp);bank=w/"bank";prog=w/"whole.exe";cs=w/"Replay.cs";ix=w/"Index.cs"
        data="".join(",".join(map(str,q))+"\n" for q in donors.values()).encode("ascii")
        bank.write_bytes(data);cs.write_text(source,encoding="utf8");ix.write_text(index,encoding="utf8")
        subprocess.run([old.CSC,"/nologo","/optimize+","/main:WholeEntry",f"/out:{prog}",cs,ix,impl],check=True)
        subprocess.run(list(map(str,[prog,bank,a.cut,a.block,a.first,a.last,out])),check=True)
    small,large,blocks=map(int,(out/"size.txt").read_text().split())
    cases=[];hits=[]
    keys=("first","stop","pairs","radial","coordinate","partial_maps","placements")
    for f in sorted(out.glob("block-*.txt")):
        vals=list(map(int,f.read_text().split()));assert len(vals)==len(keys)
        row=dict(zip(keys,vals));cases.append(row)
        if not row["placements"]:continue
        for line in f.with_suffix(".txt.paths").read_text().splitlines():
            cut,key,raw=line.split();q=list(map(int,raw.split(",")));old.valid(q,9)
            assert len(q)==193 and min(name(steps(q)),name(steps(q)[::-1]))==bytes(map(int,key))
            long=192-a.cut;pieces=[]
            for segment in (q[:long+1],q[long:]):
                donor,base,rev=origin(segment,donors)
                e=len(segment)-1
                entry=[e,donor,base+e if rev else base,-1 if rev else 1]
                pieces.append(placement(donors[donor],segment,entry))
            hit=dict(vertices=q,shorter=a.cut,pieces=pieces,bank_order="131 record donors followed by 1,042 shorter donors")
            hits.append(hit);save(HERE.parent/"longer-snake.json",hit)
    full=[r["first"] for r in cases]==list(range(0,small,a.block)) and not hits
    totals={k:sum(r[k] for r in cases) for k in keys[2:]}
    expected=small*(small+1)//2 if a.cut==96 else small*large
    if full:assert totals["pairs"]==expected
    info=dict(short=a.cut,long=192-a.cut,donors=len(donors),short_shapes=small,long_shapes=large,
              complete=full,block_size=a.block,blocks=blocks,exhaustive_pairs=expected,
              counts=totals,witnesses=hits,cases=cases,bank_sha256=sha256(data).hexdigest(),csv_sha256=csv_hash,
              join_sha256=sha256(source.encode()).hexdigest(),radial_sha256=sha256(index.encode()).hexdigest(),
              search_sha256=sha256(impl.read_bytes()).hexdigest())
    save(HERE/f"whole-{a.cut}-{a.block}.json",info)
    print(a.cut,small,large,full,len(cases),blocks,totals,flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("cut",type=int,nargs="?",default=96)
    p.add_argument("--block",type=int,default=800);p.add_argument("--first",type=int,default=0)
    p.add_argument("--last",type=int,default=100000)
    run(p.parse_args())
