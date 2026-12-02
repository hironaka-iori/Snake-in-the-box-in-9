"""Screen and solve inserted four-omitted-coordinate traces using literal Q4 fibres."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
M=HERE.parents[1];ROOT=M.parent
PRIOR=M/"306-joining-interior-segments/colour"
sys.path.insert(0,str(PRIOR))
from colour import CSC,project,key,banks

def main(a):
    raw,_,refs,_,dim=banks("q8" if a.group=="control8" else "records")
    if a.group=="control8":
        q=json.loads((M/"276-partners-of-optimal-arms/input-arms.json").read_bytes())["published"]["Carlson"]["geometric_vertices"]
        raw=[q[:-1]]
    if a.group=="control9":raw=[raw[0][:-1]]
    if a.group=="coil":
        q=json.loads((M/"243-coil-opening/coil9.json").read_bytes())["q9_rows"][0]["vertices"]
        assert len(set(q))==192
        pos={v:i for i,v in enumerate(q)}
        assert all({pos[z] for z in (v^(1<<a) for a in range(9)) if z in pos}=={(i-1)%192,(i+1)%192} for i,v in enumerate(q))
        raw=[(q*3)[i:i+193] for i in range(192)]
    operation="trace" if a.group=="coil" else "insert"
    end=min(a.stop or len(raw),len(raw));upper=min(a.last,(1<<dim)-1)
    assert a.start<end and 0<=a.first<=upper
    src=(PRIOR/"Colour.cs").read_text().replace("class Colour {","partial class Colour {")
    with TemporaryDirectory() as tmp:
        w=Path(tmp);base=w/"Base.cs";exe=w/"insert.exe";data=w/"input";out=w/"result"
        base.write_text(src,encoding="ascii")
        data.write_text("\n".join(",".join(map(str,q)) for q in raw)+"\n",encoding="ascii")
        digest=sha256(data.read_bytes()).hexdigest()
        subprocess.run([CSC,"/nologo","/optimize+","/main:InsertEntry",f"/out:{exe}",base,PRIOR/"Four.cs",HERE/"Screen.cs"],check=True)
        subprocess.run(list(map(str,[exe,data,dim,a.cap,a.start,end,a.first,upper,operation,a.mode,out])),check=True)
        rows=[];hits=[];types=[]
        for line in out.read_text().splitlines():
            tag,*v=line.split()
            if tag=="TYPES":types=list(map(int,v));continue
            if tag=="ROW":
                r=list(map(int,v))
                if a.mode!="screen":assert r[2]==sum(r[3:8])
                rows.append(r);continue
            assert tag=="PATH"
            source,axes,at,direction=map(int,v[:4]);q=list(map(int,v[4].split(',')))
            pos={v:i for i,v in enumerate(q)};assert len(pos)==len(q) and all(0<=v<1<<dim for v in q)
            assert all((v^u).bit_count()==1 for v,u in zip(q,q[1:]))
            assert all(abs(i-pos.get(v^(1<<j),i))<=1 for i,v in enumerate(q) for j in range(dim))
            b=project(raw[source],axes,dim)
            if operation=="insert":
                d=0 if direction<0 else 1<<direction;b=b[:at+1]+[s^d for s in b[at:]]
            assert project(q,axes,dim)==b
            hit=dict(source=source,omitted=axes,at=at,visible_direction=direction,vertices=q,archive=refs.get(key(q)))
            hits.append(hit)
            if dim==9 and len(q)>=193:(HERE.parent/"longer-snake.json").write_text(json.dumps(hit)+"\n")
    total=list(map(sum,zip(*[row[1:] for row in rows])))
    result=dict(group=a.group,mode=a.mode,source_range=[a.start,end],mask_range=[a.first,upper],cap=a.cap,
                columns=["source","charts","attempts","invalid_fibre","direct_conflict","no_assignment","capped","success","anchored","nodes"],
                source_sha256=[sha256(s).hexdigest() for s in (src.encode(),(PRIOR/"Four.cs").read_bytes(),(HERE/"Screen.cs").read_bytes())],
                bank_sha256=digest,fibre_types=types,rows=rows,totals=total,positive=hits,
                complete_negative=len(rows)==end-a.start and not hits and a.mode!="screen" and total[5]==0)
    name=f"{a.group}-{a.mode}-{a.start}-{end}-m{a.first}-{upper}-cap{a.cap}"
    (HERE/(name+".json")).write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="ascii")
    print(name,total,types,[len(r["vertices"])-1 for r in hits],flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("group",choices=["control8","control9","coil","records"]);p.add_argument("mode",choices=["screen","all","ends"])
    p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int);p.add_argument("--cap",type=int,default=3000)
    p.add_argument("--first",type=int,default=0);p.add_argument("--last",type=int,default=511)
    main(p.parse_args())
