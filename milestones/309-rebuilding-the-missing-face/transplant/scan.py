"""Find the longest donor interval whose union with the transplanted face is a linear forest."""
import argparse
from collections import Counter
from itertools import permutations
import json
import csv,io,runpy
from zipfile import ZipFile
from math import comb
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
PREVIOUS=M/"308-rebuilding-two-arms"
RARE=PREVIOUS/"theory/profiles/missing"
CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")

def load(f):
    return json.loads(f.read_bytes())

def save(f,data):
    f.write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="ascii")

def orbit():
    base=next(t["vertices"] for t in load(PREVIOUS/"theory/direct_faces.json")["orbits_of_16"] if t["orbit"]==960)
    masks=set()
    for perm in permutations(range(5)):
        moved=[sum(((v>>a)&1)<<perm[a] for a in range(5)) for v in base]
        for offset in range(32):masks.add(sum(1<<(v^offset) for v in moved))
    assert len(masks)==960
    return sorted(masks)

def donors(bank):
    if bank=="records":return 9,[r["vertex_sequence"] for r in load(M.parent/"work/bank9.json")]
    if bank=="near190":
        with ZipFile(M.parent/"work/record_snakes.csv.zip") as z:
            rows=csv.DictReader(io.StringIO(z.read("snakes_dim9_190.csv").decode()))
            return 9,[list(map(int,r["vertices"].split())) for r in rows]
    if bank=="pool189":
        d=runpy.run_path(str(M/"307-escaping-the-projection-family/threshold/search.py"))
        old,_=d["initial"]()
        return 9,old+load(M/"307-escaping-the-projection-family/threshold/167/construction.json")["target_paths"]
    if bank=="control9":return 9,[load(RARE/"snake-165.json")["vertices"]]
    if bank=="control8":return 8,[load(RARE/"shortest-scaffold-25.json")["vertices"]]
    if bank=="eight":
        return 8,[r["path"] for r in load(M/"248-rooted-arm-capacity/parents.json")["rows"] if r["edges"]==98]
    raise ValueError(bank)

def vertices(mask,axes,f):
    ab=[a for a in range(9) if axes>>a&1]
    return [f|sum(1<<a for i,a in enumerate(ab) if j>>i&1) for j in range(32) if mask>>j&1]

def forest(S,n):
    S=set(S);neigh={v:[v^(1<<a) for a in range(n) if v^(1<<a) in S] for v in S}
    assert max(map(len,neigh.values()))<=2
    out=[]
    for v in sorted(S):
        if v not in S or len(neigh[v])>1:continue
        chain=[];old=None
        while v is not None:
            S.remove(v);chain.append(v);old,v=v,next((u for u in neigh[v] if u!=old),None)
        out.append(chain)
    assert not S
    return out

def main(a):
    n,bank=donors(a.bank);part=bank[a.start:a.stop]
    wname=f"{a.bank}-{a.start}-{a.start+len(part)}-{a.minimum}"
    dest=HERE/(wname+".json");masks=orbit()
    with TemporaryDirectory() as raw:
        t=Path(raw);inp=t/"in";orb=t/"masks";rows=t/"cases";s=t/"s";exe=t/"scan.exe"
        inp.write_text("".join(",".join(map(str,q))+"\n" for q in part))
        orb.write_text("\n".join(map(str,masks)))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Scan.cs"],check=True)
        subprocess.run(list(map(str,[exe,inp,orb,n,a.minimum,a.cap,rows,s])),check=True)
        summary=[]
        for lineno,line in enumerate(s.read_text().splitlines()):
            ix,best,charts,intervals,accepted=map(int,line.split())
            assert ix==lineno and charts==comb(n,5)*(1<<(n-5))*960
            summary.append(dict(source=ix+a.start,maximum=best if best>=a.minimum else None,charts=charts,geometric_candidates=intervals,accepted=accepted))
        cases=[]
        for line in rows.read_text().splitlines():
            ix,l,r,axes,f,oi,k,count=map(int,line.split())
            q=part[ix];face=set(vertices(masks[oi],axes,f));seg=q[l:r+1]
            assert {v for v in seg if v&~axes==f}<=face
            comps=forest(face|set(seg),n)
            assert len(comps)==k and len(set(seg)|face)==count
            cases.append(dict(source=ix+a.start,interval=[l,r],axes=axes,fixed=f,mask=masks[oi],components=k,occupancy=count))
        assert len(summary)==len(part)
        for row in summary:
            choices=[t["interval"][1]-t["interval"][0] for t in cases if t["source"]==row["source"]]
            assert row["maximum"]==(max(choices) if choices else None)
        if a.bank.startswith("control"):assert summary[0]["maximum"]==len(part[0])-1
        save(dest,dict(bank=a.bank,dimension=n,minimum=a.minimum,rows=summary,cases=cases))
        print(wname,Counter(r["maximum"] for r in summary),"saved",len(cases),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("bank",choices=["control8","control9","eight","records","near190","pool189"])
    p.add_argument("start",type=int);p.add_argument("stop",type=int);p.add_argument("minimum",type=int)
    p.add_argument("--cap",type=int,default=8)
    main(p.parse_args())
