"""Join arbitrary donor intervals and enumerate both unrestricted exterior tails."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
LAST=M/"305-rebuilding-the-middle"
sys.path.insert(0,str(LAST/"construct"))
from assemble import bank,locate,verify,save,shape,CSC
sys.path.insert(0,str(LAST/"bridges"))
from tight import once

def main(a):
    n,limit,donors,archive=bank(a.bank)
    assert all(0<x<=a.base-x for x in a.cut)
    out=HERE/f"{a.bank}-{a.base}";out.mkdir(exist_ok=True)
    src=(M/"301-arbitrary-cut-arms/Replay.cs").read_text()
    src=once(src,"class Replay {","partial class Replay {")
    src=once(src,"public bool Fits(Bands room){","public int At(int d){return d==9?last:(int)((low>>(8*(d-1)))&255UL);}\n        public bool Fits(Bands room){")
    start=src.index("if(shapes.Add(key)) {");end=src.index("return;",start)
    src=src[:start]+"ExtendCore(q,key);\n            "+src[end:]
    ix=(LAST/"bridges/Tight.cs").read_text()
    ix=once(ix,"Join(longer,shorter[index]);mask^=bit;\n                    if(placements!=0)return;","Join(longer,shorter[index]);mask^=bit;\n                    if(winner)return;")
    reg=(LAST/"construct/Regrow.cs").read_text()
    reg=once(reg,"if(leftLength<rightLength)Array.Reverse(q);","Array.Reverse(q);")
    native=(HERE/"Anchor.cs").read_bytes()
    with TemporaryDirectory() as temp:
        w=Path(temp);exe=w/"anchor.exe"
        for f,s in (("Base.cs",src),("Index.cs",ix),("Regrow.cs",reg)):(w/f).write_text(s)
        data="".join(",".join(map(str,q))+"\n" for q in donors.values()).encode("ascii")
        (w/"bank").write_bytes(data);(w/"known").write_text("\n".join(sorted(archive)))
        subprocess.run([CSC,"/nologo","/optimize+","/main:AnchorMain",f"/out:{exe}",w/"Base.cs",w/"Index.cs",w/"Regrow.cs",HERE/"Anchor.cs"],check=True)
        subprocess.run(list(map(str,[exe,w/"bank",w/"known",n,a.base,limit,",".join(map(str,a.cut)),a.block,out])),check=True)
    results=[]
    receipts={}
    for f in sorted((HERE/"runs").glob("anchor-*.json")):
        line=json.loads(f.read_bytes())["arguments"]
        if line[:2]!=[a.bank,str(a.base)]:continue
        stop=line.index("--block") if "--block" in line else len(line)
        value=int(line[stop+1]) if stop<len(line) else 2200
        for cut in line[2:stop]:receipts.setdefault(int(cut),value)
    for cut in a.cut:receipts.setdefault(cut,a.block)
    for f in sorted(out.glob("*.txt")):
        counts,matched,fresh=(list(map(int,row.split())) for row in f.read_text().splitlines())
        s,t,sm,lg=counts[:4]
        result=dict(zip(("left","right","left_shapes","right_shapes","pairs","radial","coordinate","maps","placements","expanded","cache_resets","free_visits"),counts))
        result["block_size"]=receipts.get(s)
        result["known"]={limit-2+i:x for i,x in enumerate(matched)}
        result["other"]={limit-2+i:x for i,x in enumerate(fresh)}
        result["complete"]=sm*lg==counts[4] and (n!=9 or fresh[-1]==0)
        result["examples"]=[]
        for line in f.with_suffix(".paths").read_text().splitlines():
            l,x,y,r,key,raw=line.split();l,x,y,r=map(int,(l,x,y,r));q=list(map(int,raw.split(",")))
            verify(q,n);assert s==x and t==y and len(q)==l+x+y+r+1 and key==shape(q)
            entry=dict(vertices=q,free=[l,r],edges=len(q)-1,known=key in archive)
            if not result["examples"] or len(q)==limit+1:
                entry["left_source"]=locate(q[l:l+x+1],donors,False)
                entry["right_source"]=locate(q[l+x:l+x+y+1],donors,False)
            if n==9 and len(q)==193:save(HERE.parent/"longer-snake.json",entry)
            result["examples"].append(entry)
        results.append(result)
    save(out.with_suffix(".json"),dict(base=a.base,target=limit,donors=len(donors),bank=a.bank,
         sources={k:sha256(v).hexdigest() for k,v in (("permutation",src.encode()),("radial",ix.encode()),("free",reg.encode()),("enumerator",native),("donors",data))},cuts=results))
    print([(r["left"],r["known"],r["other"],r["pairs"]) for r in results],flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("bank",choices=["all","outside8"]);p.add_argument("base",type=int)
    p.add_argument("cut",type=int,nargs="+");p.add_argument("--block",type=int,default=2200)
    main(p.parse_args())

