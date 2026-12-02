"""Join every closed facet at 188, then search successive returns at 189 or above."""
import argparse
from collections import Counter
import gzip
import io
from importlib.util import module_from_spec,spec_from_file_location
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
LAST=HERE.parent/"299-generated-facets"
spec=spec_from_file_location("descend299",LAST/"free/descent188/run.py")
old=module_from_spec(spec);spec.loader.exec_module(old)
old.HERE=HERE


def load(file):
    with gzip.open(file,"rt",encoding="utf8") as f:return json.load(f)


def dump(file,data):
    tmp=file.with_suffix(".tmp")
    with tmp.open("wb") as raw,gzip.GzipFile(fileobj=raw,mode="wb",mtime=0,compresslevel=4) as compressed:
        with io.TextIOWrapper(compressed,encoding="utf8") as f:
            json.dump(data,f,separators=(",",":"))
    tmp.replace(file)


def inputs(level):
    sites,parents=old.closure()
    known={old.shape(q) for q in parents}
    first=0
    for i in range(1,level):
        r=load(HERE/f"level-{i}.json.gz")
        assert r["complete"] and r["input_hash"]==old.stamp(sites)
        first=len(sites)
        sites.extend(bytes(f["points"]) for f in r["facets"])
        known.update(old.shape(p["path"]) for p in r["paths"])
    return sites,known,first


def join_source(directory,count,component_file=None):
    src=old.PREV/"forest_join.cs"
    if count<=25000 and component_file is None:return src
    # Exactly one block stores each possible target facet. The other side still
    # ranges over every source, with the original endpoint orientation convention.
    text=src.read_text(encoding="utf8")
    changes=[
        ("var table=new Dictionary<ulong,List<Variant>>();",
         "for(int block=0;block<banks.Count;block+=6000){\n            var table=new Dictionary<ulong,List<Variant>>();"),
        ("foreach(var f in banks)foreach(var a in Variants(f,e)){",
         "foreach(var f in banks)if(f.id>=block && f.id<block+6000)foreach(var a in Variants(f,e)){"),
        ("if(f.id>=firstId && f.id<lastId)foreach(var b",
         "if(f.id>=firstId && f.id<lastId && (f.id>=novelThreshold || (e==0 && block+6000>novelThreshold)))foreach(var b"),
        ('Console.WriteLine("PART "+e+', '}\n            Console.WriteLine("PART "+e+')]
    if count>25000:
        for before,after in changes:
            assert text.count(before)==1
            text=text.replace(before,after)
    if component_file is not None:
        before="if(path.Count!=left.forest.sites.Length+right.forest.sites.Length)return false;"
        assert text.count(before)==1
        path=str(component_file).replace('"','""')
        after=f'''if(path.Count!=left.forest.sites.Length+right.forest.sites.Length){{
            if(bad==0 && left.forest.sites.Length+right.forest.sites.Length>=191)
                File.AppendAllText(@"{path}",left.forest.id+" "+right.forest.id+" "+code+" "+shift+Environment.NewLine);
            return false;
        }}'''
        text=text.replace(before,after)
    out=directory/"BlockedJoin.cs";out.write_text(text,encoding="utf8")
    return out


def main(a):
    sites,known,first=inputs(a.level)
    threshold=a.target or (188 if a.level==1 else 189)
    if a.level>1:assert threshold>=189
    stop=len(sites) if a.stop is None else min(a.stop,len(sites))
    name=f"level-{a.level}" if a.target is None else f"probe-{a.level}-{a.target}"
    if a.start or stop<len(sites):name+=f"-{a.start}-{stop}"
    dest=HERE/(name+".json.gz")
    if dest.exists():raise ValueError("Existing finished ledger "+str(dest))
    print("begin",name,len(sites),"facets, with new indices starting at",first,flush=True)
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp);exe=tmp/"joins.exe"
        parts=tmp/"components" if a.level>1 and a.target is None else None
        subprocess.run([old.CSC,"/nologo","/optimize+",f"/out:{exe}",join_source(tmp,len(sites),parts)],check=True)
        rows,complete,counts=old.explore(sites,known,threshold,first,0,a.start,stop,tmp,exe)
        if parts is not None:
            maps=[list(map(int,line.split())) for line in parts.read_text().splitlines()] if parts.exists() else []
            old.save(HERE/(name+"-disconnected.json"),dict(input_hash=old.stamp(sites),placements=maps))
    if not complete:assert any(len(r["path"])>=193 for r in rows)
    for r in rows:
        if len(r["path"])>=193:
            old.valid(r["path"],9);old.save(HERE/"longer-snake.json",r)
    print("enumerated",len(rows),"new paths",counts[-1:],flush=True)
    seen=set(sites);facets=[]
    if a.target is None:
        for i,r in enumerate(rows):
            for axis,side,key in old.sections(r["path"]):
                if key not in seen:
                    seen.add(key);facets.append(dict(source=[i,axis,side],points=list(key)))
    summary=dict(level=a.level,target=threshold,start=a.start,stop=stop,first_new=first,
                 input_size=len(sites),input_hash=old.stamp(sites),complete=complete,counts=counts,
                 new_paths=dict(Counter(r["edges"] for r in rows)),new_facets=len(facets))
    dump(dest,dict(**summary,paths=rows,facets=facets))
    old.save(HERE/(name+"-summary.json"),summary)
    print(summary,flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("level",type=int);p.add_argument("--target",type=int)
    p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int)
    main(p.parse_args())
