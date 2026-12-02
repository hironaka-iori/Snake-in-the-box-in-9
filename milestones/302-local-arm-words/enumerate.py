"""Search the induced paths that use only local transition words present in the donors."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
import json
import io
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def save(path,value):
    pending=path.with_suffix(".pending")
    pending.write_text(json.dumps(value,separators=(",",":"))+"\n",encoding="utf8")
    pending.replace(path)


def normal(steps):
    names={}
    return "".join(str(names.setdefault(axis,len(names))) for axis in steps)


def shape(steps):
    return min(normal(steps),normal(steps[::-1]))


def coordinates(q):
    return [(u^v).bit_length()-1 for u,v in zip(q,q[1:])]


def verify(q,dim):
    index={v:i for i,v in enumerate(q)}
    assert len(q)==len(index) and all(0<=v<1<<dim for v in q)
    assert all((u^v).bit_count()==1 for u,v in zip(q,q[1:]))
    assert all(abs(i-index.get(v^(1<<j),i))<=1 for i,v in enumerate(q) for j in range(dim))


def bank(dim,group="all"):
    if dim==9:
        file=ROOT/"work/bank9.json"
        paths=[r["vertex_sequence"] for r in json.loads(file.read_bytes())]
    else:
        file=HERE.parent/"248-rooted-arm-capacity/parents.json"
        paths=[r["path"] for r in json.loads(file.read_bytes())["rows"] if r["edges"]==96]
    for q in paths:verify(q,dim)
    assert len(paths)==len({shape(coordinates(q)) for q in paths})==(131 if dim==9 else 11)
    if group=="outside":
        assert dim==8
        published=HERE.parent/"276-partners-of-optimal-arms/input-arms.json"
        path=json.loads(published.read_bytes())["published"]["Carlson"]["geometric_vertices"]
        segments={shape(coordinates(path[i:i+97])) for i in range(len(path)-96)}
        paths=[q for q in paths if shape(coordinates(q)) not in segments]
        assert len(paths)==8
    return paths,file


def words(paths,k):
    table={}
    for i,q in enumerate(paths):
        steps=coordinates(q)
        for j in range(len(steps)-k+1):
            w=steps[j:j+k]
            for direction,local in enumerate((w,w[::-1])):
                table.setdefault(normal(local),(i,j,direction))
    return table


def check_word(word,dim,k,table):
    vertices=[0]
    for c in word:vertices.append(vertices[-1]^(1<<int(c)))
    verify(vertices,dim)
    assert word==shape(coordinates(vertices))
    assert all(normal(word[i:i+k]) in table for i in range(len(word)-k+1))
    return vertices


def run(args):
    dim,k=args.dimension,args.k
    record,limit=(190,192) if dim==9 else (96,98)
    paths,file=bank(dim,args.group);known={shape(coordinates(q)) for q in paths}
    references=set(known)
    if dim==9:
        with ZipFile(ROOT/"work/record_snakes.csv.zip") as z:
            rows=csv.DictReader(io.StringIO(z.read("snakes_dim9_190.csv").decode()))
            references.update(shape(coordinates(list(map(int,r["vertices"].split())))) for r in rows)
        assert len(references)==1173
    roots=sorted(words(paths,k-1));table=words(paths,k)
    name=f"q{dim}-k{k}"+("-outside" if args.group=="outside" else "");shards=HERE/name
    shards.mkdir(exist_ok=True)
    basis=sha256(file.read_bytes()).hexdigest()
    source=HERE/"Words.cs";version=sha256(source.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmpdir:
        tmp=Path(tmpdir);exe=tmp/"words.exe";inp=tmp/"paths";out=tmp/"results"
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",source],check=True)
        inp.write_text("".join(",".join(map(str,q))+"\n" for q in paths),encoding="ascii")
        for first in range(args.start,min(args.end or len(roots),len(roots)),args.chunk):
            end=min(first+args.chunk,args.end or len(roots),len(roots))
            shard=shards/f"{first:04}-{end:04}.json"
            if shard.exists():
                prior=json.loads(shard.read_bytes())
                assert prior["archive_sha256"]==basis and prior["complete"] and prior["source_sha256"]==version
                continue
            positive=shards/"positive.word"
            result=subprocess.run([exe,inp,str(k),str(limit),out,str(dim),str(record),str(first),str(end),positive])
            if result.returncode==19:
                word=positive.read_text().strip()
                q=check_word(word,dim,k,table);assert len(q)==193
                save(HERE/"longer-snake.json",dict(path=q,edges=len(q)-1,word=word,k=k,dimension=dim))
                print("verified 192-edge path",flush=True)
                return
            result.check_returncode()
            lines=out.read_text().splitlines()
            assert int(lines[0].split()[1])==len(roots) and int(lines[1].split()[1])==len(table)
            levels=[int(x) for x in lines[2].split()[1].split(",")]
            assert len(levels)==limit+1 and sum(levels[:k])==end-first
            high=[]
            for line in lines[3:]:
                n,word=line.split();assert int(n)==len(word)
                check_word(word,dim,k,table)
                high.append(word)
            save(shard,dict(complete=True,archive_sha256=basis,source_sha256=version,range=[first,end],
                            first_root=roots[first],last_root=roots[end-1],counts=levels,high=high))
            print(name,first,end,sum(levels[k:]),len(high),flush=True)
    counts=[0]*(limit+1);high=set();covered=set()
    for shard in sorted(shards.glob("*.json")):
        row=json.loads(shard.read_bytes())
        assert row["source_sha256"]==version and row["archive_sha256"]==basis
        i,j=row["range"];assert covered.isdisjoint(range(i,j))
        covered.update(range(i,j));high.update(row["high"])
        counts=[x+y for x,y in zip(counts,row["counts"])]
    new=sorted(high-references)
    if dim==9 and len(covered)==len(roots):assert known<=high
    save(HERE/f"{name}.json",dict(dimension=dim,k=k,donor_group=args.group,number_of_donors=len(paths),source=str(file.relative_to(ROOT)),archive_sha256=basis,
         source_sha256=version,complete=len(covered)==len(roots),covered=len(covered),roots=len(roots),
         directed_patterns=len(table),oriented_visits=sum(counts[k:]),oriented_counts=counts,
         unoriented_high_counts=dict(Counter(map(len,high))),archived_recovered=len(high&known),
         reference_matches=dict(Counter(map(len,high&references))),
         new_high=[dict(word=w,path=check_word(w,dim,k,table)) for w in new]))
    print(name,"roots",len(covered),"/",len(roots),"high",dict(Counter(map(len,high))),"new",len(new),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("dimension",type=int,choices=(8,9))
    parser.add_argument("k",type=int)
    parser.add_argument("--start",type=int,default=0)
    parser.add_argument("--end",type=int)
    parser.add_argument("--chunk",type=int,default=32)
    parser.add_argument("--group",choices=["all","outside"],default="all")
    run(parser.parse_args())
