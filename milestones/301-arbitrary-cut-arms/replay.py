"""Replay all splits directly from the input paths, retaining every geometrically distinct join."""
import argparse
import gzip
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from cuts import HERE, old, save, name


def main(group):
    if group in ("records","records191"):
        source=HERE.parents[1]/"work/bank9.json"
        q=[r["vertex_sequence"] for r in old.read(source)]
        dim,total,start,end=9,192,39,96
        if group=="records191":total,start,end=191,1,95
    else:
        source=HERE.parent/"248-rooted-arm-capacity/parents.json"
        rows=old.read(source)["rows"]
        q=[r["path"] for r in rows if r["edges"]==96 and (group=="q8" or r["donor_index"] not in (15,16,17))]
        dim,total,start,end=(8,97,1,48) if group=="q8-other97" else (8,98,2,49)
    with TemporaryDirectory() as tmp:
        w=Path(tmp);inp=w/"donors";exe=w/"replay.exe";log=w/"counts"
        words=HERE/("replay-"+group+"-paths.txt")
        inp.write_text("".join(",".join(map(str,p))+"\n" for p in q),encoding="ascii")
        subprocess.run([old.CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Replay.cs"],check=True)
        subprocess.run(list(map(str,[exe,inp,dim,total,start,end,log,words])),check=True)
        names=["short","short_shapes","long_shapes","pairs","shell_pass","coordinate_pass","partial_maps","placements","path_shapes"]
        rows=[dict(zip(names,map(int,line.split()))) for line in log.read_text().splitlines()]
    all_shapes=set()
    grown={}
    with words.open(encoding="ascii") as stream:
        for line in stream:
            cut,word,path=line.split()
            p=list(map(int,path.split(",")))
            if word not in all_shapes:
                old.valid(p,dim)
                if total in (97,191):
                    occupied=set(p)
                    for ray in (p,p[::-1]):
                        for j in range(dim):
                            v=ray[-1]^(1<<j)
                            if v in occupied or {v^(1<<i) for i in range(dim)}&occupied!={ray[-1]}:continue
                            child=ray+[v];old.valid(child,dim)
                            steps=bytes((a^b).bit_length()-1 for a,b in zip(child,child[1:]))
                            child_word=min(name(steps),name(steps[::-1]))
                            grown.setdefault(child_word,dict(cut=int(cut),source_word=word,path=child))
                            if dim==9:save(HERE/"longer-snake.json",grown[child_word])
            assert len(p)==total+1
            seq=bytes((a^b).bit_length()-1 for a,b in zip(p,p[1:]))
            assert min(name(seq),name(seq[::-1]))==bytes(map(int,word))
            all_shapes.add(word)
            if dim==9 and total>=192:save(HERE/"longer-snake.json",dict(cut=int(cut),path=p,word=word))
    if all_shapes:
        compressed=words.with_suffix(".txt.gz")
        compressed.write_bytes(gzip.compress(words.read_bytes(),mtime=0))
    words.unlink()
    assert [r["short"] for r in rows]==list(range(start,end+1)) or (total>=192 and all_shapes)
    for r in rows:
        if group=="records191":continue
        cert=old.read(HERE/("cuts-"+group)/f"{r['short']:02}.json")
        assert all(r[key]==cert[key] for key in ("short_shapes","long_shapes"))
        assert (r["placements"]>0)==("path" in cert)
        if cert["exhaustive"]:assert cert["pairs"]==r["pairs"]
    result=dict(group=group,source_sha256=sha256(source.read_bytes()).hexdigest(),
                code_sha256=sha256((HERE/"Replay.cs").read_bytes()).hexdigest(),
                unique_shapes=len(all_shapes),rows=rows,totals={k:sum(r[k] for r in rows) for k in names[3:-1]})
    if group=="records191":
        archive=set()
        for p in q:
            seq=bytes((x^y).bit_length()-1 for x,y in zip(p,p[1:]))
            archive.add("".join(map(str,min(name(seq),name(seq[::-1])))))
        assert len(archive)==131 and archive<=all_shapes
        result.update(new_191=sorted(all_shapes-archive),archive_191_recovered=len(archive))
    if total in (97,191):result.update(one_edge_extensions=list(grown.values()))
    save(HERE/("replay-"+group+".json"),result)
    print(group,len(rows),result["totals"],"unique path shapes",len(all_shapes))


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("group",choices=["records","records191","q8","q8-other","q8-other97"])
    main(p.parse_args().group)
