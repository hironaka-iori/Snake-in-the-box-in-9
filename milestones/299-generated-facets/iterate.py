"""Iterate complete facet recombination with a floor of 189 edges, searching first for 192."""
import argparse
import csv
import io
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from extensions import parent_paths,shape
from recombine import CSC,HERE,PREV,read,save,sections,valid


def validate_placement(q,sites,a,b,code,shift):
    axes=[(code>>(3*(7-j)))&7 for j in range(8)]
    assert sorted(axes)==list(range(8)) and 0<=shift<256
    left={shift^sum(((v>>j)&1)<<k for j,k in enumerate(axes)) for v in sites[a]}
    assert set(q)==left|{v+256 for v in sites[b]}
    index={v:i for i,v in enumerate(q)}
    assert len(q)==len(index) and all((v^w).bit_count()==1 for v,w in zip(q,q[1:]))
    assert all(abs(index.get(v^(1<<k),i)-i)<=1 for i,v in enumerate(q) for k in range(9))
    return axes


def main(levels):
    root=HERE.parents[1]
    with ZipFile(root/"work/record_snakes.csv.zip") as z:
        rows=csv.DictReader(io.StringIO(z.read("snakes_dim9_190.csv").decode()))
        seen={shape(list(map(int,r["vertices"].split()))) for r in rows}
    seen.update(shape(r["vertex_sequence"]) for r in read(root/"work/bank9.json"))
    assert len(seen)==1173
    seen.update(parent_paths())
    ledger=read(HERE/"g2-joins-189-0-12918-100000.json")
    assert ledger["complete"]
    seen.update(shape(r["path"]) for r in ledger["paths"])
    assert len(seen)==1173+912+468
    sites=[bytes(r["points"]) for r in read(PREV/"extended.json")+read(HERE/"generation2.json")]
    known=set(sites)
    assert len(known)==len(sites)==15498
    first=12918
    folder=HERE/"generations";folder.mkdir(exist_ok=True)
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/"join.exe";src=Path(tmp)/"sites.txt"
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",PREV/"forest_join.cs"],check=True)
        for level in range(3,levels+1):
            if first==len(sites):break
            dest=folder/f"level-{level}.json"
            bank_digest=sha256(b"".join(len(p).to_bytes(2,"big")+p for p in sites)).hexdigest()
            if dest.exists():
                data=read(dest)
                assert data["first_new"]==first and data["catalogue_sha256"]==bank_digest and data["complete"]
                for r in data["paths"]:seen.add(shape(r["path"]))
                first=len(sites)
                for r in data["facets"]:
                    p=bytes(r["points"]);assert p not in known
                    sites.append(p);known.add(p)
                continue
            with src.open("w",encoding="ascii") as f:
                for i,p in enumerate(sites):print(i,*p,file=f)
            paths=[];counts=[];complete=False
            args=[exe,src,8,189,192,-1,"census",first]
            with subprocess.Popen(list(map(str,args)),stdout=subprocess.PIPE,text=True) as proc:
                for line in proc.stdout:
                    t=line.split()
                    if t[0]=="PART":counts.append(list(map(int,t[1:])));continue
                    if t[0] in ("DONE","STOP"):complete=t[0]=="DONE";continue
                    assert t[0]=="PATH"
                    q=list(map(int,t[5].split(",")));key=shape(q)
                    if key in seen:continue
                    a,b,code,shift=map(int,t[1:5]);assert max(a,b)>=first
                    axes=validate_placement(q,sites,a,b,code,shift)
                    row=dict(first=a,second=b,axes=axes,shift=shift,path=q)
                    seen.add(key);paths.append(row)
                    if len(q)>=193:
                        valid(q,9)
                        save(HERE/"longer-snake.json",dict(edges=len(q)-1,generation=level,**row))
                if proc.wait():raise RuntimeError("Incomplete enumeration")
            if not complete:
                assert any(len(r["path"])>=193 for r in paths)
            extra=[]
            for i,r in enumerate(paths):
                for a,s,points in sections(r["path"]):
                    if points not in known:
                        known.add(points);extra.append(dict(points=list(points),source=[i,a,s]))
            summary=dict(generation=level,first_new=first,inputs=len(sites),catalogue_sha256=bank_digest,
                         complete=complete,counts=counts,extra_path_counts=dict(Counter(len(r["path"])-1 for r in paths)),
                         extra_facets=len(extra))
            save(dest,dict(**summary,paths=paths,facets=extra))
            print(level,"input",len(sites),"new paths",summary["extra_path_counts"],"new facets",len(extra),flush=True)
            if not complete:return
            first=len(sites);sites.extend(bytes(r["points"]) for r in extra)
            if not extra:print("Fixed point at",len(sites),"facets and",len(seen),"path shapes",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("--levels",type=int,default=12)
    main(parser.parse_args().levels)
