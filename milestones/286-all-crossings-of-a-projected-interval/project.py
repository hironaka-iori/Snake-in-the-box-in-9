"""Optimise every contiguous contracted projection of the archived Q9 donors and Q8 controls."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(next(HERE.parent.glob("285-*"))))
from lifts import input_paths, save, verify
from prefix import compile_worker

def inputs():
    for tag,p in input_paths(): yield tag,9,p
    parents=json.loads(next(HERE.parent.glob("248-*/parents.json")).read_bytes())["rows"]
    for r in parents:
        if r["edges"]==96:yield "q8-96-"+str(r["donor_index"]),8,r["path"]
    pub=json.loads(next(HERE.parent.glob("276-*/input-arms.json")).read_bytes())["published"]
    for src,r in pub.items():
        if isinstance(r,dict) and "geometric_vertices" in r:
            yield "q8-98-"+src,8,r["geometric_vertices"]
            break

def project(path,axis):
    q=[]
    for v in path:
        w=v & ~(1<<axis)
        if not q or w!=q[-1]:q.append(w)
    assert len(q)==len(set(q))
    return q

if __name__=="__main__":
    archive={tag:(d,p) for tag,d,p in inputs()}
    for d,p in archive.values():
        assert max(p)<1<<d
        verify(p)
    assert any(k.startswith("q8-98-") for k in archive)
    with TemporaryDirectory() as build:
        temp=Path(build)
        worker=compile_worker(HERE/"Lift.cs",temp)
        inp=temp/"donors.tsv"
        inp.write_bytes("".join(f"{tag}\t{d}\t"+",".join(map(str,p))+"\n" for tag,(d,p) in archive.items()).encode())
        out=temp/"results.tsv"
        subprocess.run([str(worker),str(inp),str(out)],check=True)
        rows={}
        for line in out.read_text().splitlines():
            tag,axis,length,windows,considered,components,leaves,maximum,left,right,raw=line.split("\t")
            axis,length,windows,considered,components,leaves,maximum,left,right=map(int,(axis,length,windows,considered,components,leaves,maximum,left,right))
            d,p=archive[tag]
            q=project(p,axis)
            assert length==len(q) and windows==length*(length+1)//2
            path=list(map(int,raw.split(","))) if raw else p
            assert len(path)-1==maximum and max(path)<(1<<d) and project(path,axis)==q[left:right+1]
            rec=dict(maximum=maximum,projected_sites=length,windows=windows,colour_models=considered,largest_component_count=components,improvements=leaves)
            if raw:
                verify(path)
                rec.update(window=[left,right],path=path)
            rows.setdefault(tag,{})[str(axis)]=rec
        assert set(rows)==set(archive) and all(len(r)==archive[k][0] for k,r in rows.items())
        save(HERE/"projection-results.json",dict(donor_input_sha256=sha256(inp.read_bytes()).hexdigest(),worker_source_sha256=sha256((HERE/"Lift.cs").read_bytes()).hexdigest(),rows=rows))
        groups={}
        for tag,r in rows.items():
            family=tag.split("-")[0] if not tag.startswith("q8") else "-".join(tag.split("-")[:2])
            g=groups.setdefault(family,dict(donors=0,windows=0,colour_models=0,maxima=Counter(),improved_axes=0))
            g["donors"]+=1
            g["windows"]+=sum(s["windows"] for s in r.values())
            g["colour_models"]+=sum(s["colour_models"] for s in r.values())
            g["improved_axes"]+=sum("path" in s for s in r.values())
            g["maxima"][max(s["maximum"] for s in r.values())]+=1
        save(HERE/"summary.json",groups)
        print(groups)
