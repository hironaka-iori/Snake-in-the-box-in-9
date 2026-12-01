"""Classify record-length window rebuilds, using a cached index of archive transition words."""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from proof_volumes import ProofVolumes
import json
import sys
from importlib.util import module_from_spec, spec_from_file_location
from blocks import HERE, cases, cube, donors
spec=spec_from_file_location("free_block_degree_model",HERE/"compact.py")
degree_model=module_from_spec(spec);spec.loader.exec_module(degree_model)
decision=degree_model.decision
sys.path.insert(0,str(HERE/"peers"))
from search_peers import affine, edges, records, signature
from corners import shape


@lru_cache(maxsize=8)
def index(dim,length):
    result=defaultdict(list)
    bank=records(dim)[0]
    for n,(_,path,word) in enumerate(bank):
        for i in range(len(path)-length):
            key,labels=signature(word[i:i+length])
            result[key].append((n,i,labels))
    return result


def compatible(job):
    dim,path=job["dimension"],job["path"]
    pins={path[i] for a,b in job["blocks"] for i in range(a,b+1)}
    a,b=max(job["blocks"],key=lambda ab:ab[1]-ab[0])
    bank=records(dim)[0]
    table=index(dim,b-a)
    segment=path[a:b+1]
    masks={}
    for seq in (segment,segment[::-1]):
        key,end=signature(edges(seq))
        for n,i,start in table.get(key,[]):
            tag,old,word=bank[n]
            unused=sorted(set(range(dim))-set(start))
            for completion in permutations(sorted(set(range(dim))-set(end))):
                p=dict(zip(start,end));p.update(zip(unused,completion))
                perm=tuple(p[j] for j in range(dim))
                translation=seq[0]^sum(1<<perm[j] for j in range(dim) if old[i]&(1<<j))
                transformed=affine(old,word,perm,translation)
                vs=frozenset(transformed)
                if vs in masks or not pins<=vs:
                    continue
                cube.verify(transformed)
                masks[vs]=[tag,list(perm),translation]
    return masks


def run(group,trim,width,stride,seconds,lo,hi):
    folder=HERE/"closure";folder.mkdir(exist_ok=True)
    bank=donors()
    names=[f"191-{i}" for i in range(lo,hi)] if group=="191" else [group]
    label=f"{group}-t{trim}-w{width}-s{stride}-{lo}-{hi}"
    out=folder/(label+".jsonl")
    old={r["id"]:r["status"] for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    with TemporaryDirectory() as temp, out.open("ab") as log:
        work=Path(temp);tools=cube.rebuild.masks.compilers(work)
        for name in names:
            dim,path=bank[name]
            target=191 if dim==9 else 98
            volume=int(name.split("-")[1])//8 if group=="191" else 0
            archive=f"{group}-t{trim}-w{width}-s{stride}-proofs-{volume:02d}.zip"
            pack=ProofVolumes(folder/archive)
            for job in cases(name,dim,path,trim,width,stride):
                if old.get(job["id"]) in ("excluded","witness"):
                    continue
                job["target"]=target
                images=compatible(job)
                row=decision(job,seconds,work,tools,pack,images)
                row.update(maps=list(images.values()))
                if row["status"]=="witness":
                    assert len(row["path"])-1>target or shape(row["path"]) not in records(dim)[1]
                log.write((json.dumps(row,separators=(",",":"))+"\n").encode());log.flush()
                if row["status"]=="witness" and dim==9:
                    print(name,row["id"],row["length"],flush=True)
                    return
            print(name,flush=True)


if __name__=="__main__":
    run(sys.argv[1],*map(int,sys.argv[2:]))
