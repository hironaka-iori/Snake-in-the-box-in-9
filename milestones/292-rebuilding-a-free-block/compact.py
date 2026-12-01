"""Exact full-cube degree model restricted to reachable vertices around the retained runs."""
from itertools import combinations
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
from proof_volumes import ProofVolumes
import json
import subprocess
import sys
import time
from blocks import HERE, cube, donors, cases, possibilities


def formula(path, pins, dim, target):
    possible=possibilities(dim,pins)
    f=cube.G.Formula()
    x={v:f.variable() for v in sorted(possible-pins)}
    ends=[]
    for v in sorted(possible):
        old=len(pins.intersection(cube.NEAR[v]))
        ns=[x[w] for w in cube.NEAR[v] if w in x]
        off=[-x[v]] if v in x else []
        for group in combinations(ns,3-old):
            f.clauses.append(off+[-u for u in group])
        if old==2:
            continue
        e=f.variable();ends.append(e)
        if v in x:
            f.clauses.append([-e,x[v]])
        for group in combinations(ns,2-old):
            f.clauses.append([-e]+[-u for u in group])
        if old==1:
            f.clauses.append(off+[e]+ns)
        else:
            f.clauses.append(off+ns)
            for u in ns:
                f.clauses.append(off+[e,-u]+[w for w in ns if w!=u])
    cube_counts=cube.thresholds(f,ends,3)
    f.clauses.append(cube_counts[1:2])
    if len(cube_counts)==3:
        f.clauses.append([-cube_counts[2]])
    for side in (0,1):
        group=[-lit for v,lit in x.items() if v.bit_count()%2==side]
        possible_side=sum(v.bit_count()%2==side for v in possible)
        f.at_most(group,possible_side-(target+1)//2)
    f.at_most([-v for v in x.values()],len(possible)-target-1)
    return f,x


def decision(job,seconds,work,tools,pack,images=None):
    path,dim,target=job["path"],job["dimension"],job["target"]
    pins={path[i] for lo,hi in job["blocks"] for i in range(lo,hi+1)}
    f,x=formula(path,pins,dim,target)
    if images is not None:
        for image in sorted(images,key=lambda a:tuple(sorted(a))):
            assert pins<=image and image-pins<=x.keys()
            f.clauses.append([-x[v] for v in sorted(image-pins)])
    cnf,trace=work/"case.cnf",work/"trace.lrat"
    row={k:v for k,v in job.items() if k!="path"}
    row.update(cycles=[],optional_vertices=len(x),base_cnf=f.save(cnf))
    until=time.monotonic()+seconds
    while True:
        row["cnf_sha256"]=f.save(cnf)
        trace.unlink(missing_ok=True)
        try:
            run=subprocess.run([str(cube.G.SOLVER),"-q","--seed=1","--lrat","--no-binary",str(cnf),str(trace)],
                               capture_output=True,timeout=max(0,until-time.monotonic()))
        except subprocess.TimeoutExpired:
            return dict(**row,status="open")
        if run.returncode==20:
            proof=cube.certificate(f,cnf,trace,work,tools,row["cnf_sha256"],work)
            name=work/proof["proof"];proof["proof"]=name.name
            proof["volume"]=pack.store(name)
            name.unlink()
            return dict(**row,**proof,status="excluded")
        assert run.returncode==10
        model={int(w) for line in run.stdout.splitlines() if line.startswith(b"v ") for w in line.split()[1:]}
        selected=pins|{v for v,lit in x.items() if lit in model}
        cuts=[]
        for group in cube.parts(selected):
            if all(len(set(group).intersection(cube.NEAR[v]))==2 for v in group):
                cuts.append(sorted(group))
            elif pins<=set(group) and len(group)>target:
                witness=cube.order(group)
                assert max(witness)<1<<dim and pins<=set(witness)
                return dict(**row,status="witness",path=witness,length=len(witness)-1)
        assert cuts
        for c in cuts:
            f.clauses.append(cube.cycle_clause(c,pins,x))
        row["cycles"].extend(cuts)


def run(group,trim,width,stride,seconds,target):
    folder=HERE/"compact";folder.mkdir(exist_ok=True)
    label=f"{group}-t{trim}-w{width}-s{stride}-l{target}"
    out=folder/(label+".jsonl")
    old={r["id"]:r["status"] for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    bank=donors()
    names=[name for name in bank if name.startswith(group+"-")] if group in ("191","190","q8") else [group]
    pack=ProofVolumes(folder/(label+".zip"))
    with TemporaryDirectory() as tmp,out.open("ab") as log:
        work=Path(tmp);tools=cube.rebuild.masks.compilers(work)
        for name in names:
            dim,path=bank[name]
            for job in cases(name,dim,path,trim,width,stride):
                if old.get(job["id"]) in ("excluded","witness"):
                    continue
                job["target"]=target
                r=decision(job,seconds,work,tools,pack)
                log.write((json.dumps(r,separators=(",",":"))+"\n").encode());log.flush()
                if r.get("length",0)>=192 and dim==9:
                    print(r["id"],r["length"],flush=True)
                    return
            print(name,flush=True)


if __name__=="__main__":
    run(sys.argv[1],*map(int,sys.argv[2:]))
