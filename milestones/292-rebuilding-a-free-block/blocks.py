"""Release both ends and an interior interval, retaining all remaining actual vertices."""
from collections import deque
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
M = HERE.parent
sys.path.insert(0, str(next(M.glob("291-*"))/"full-cube"))
import anchor_set as cube
from corners import inputs


def donors():
    result = {tag: (dim, path) for tag, dim, path in inputs()}
    changed = json.loads(next(M.glob("290-*/seeds.json")).read_bytes())
    for key, seed in changed.items():
        result["changed-"+key] = (seed["dimension"], seed["path"])
    return result


def blocks(n, trim, start, width):
    stop = start + width
    assert 0 <= trim <= start < stop <= n-trim
    return [(a,b) for a,b in [(trim,start-1),(stop,n-trim-1)] if a<=b]


def possibilities(dim, required):
    universe = set(range(1<<dim))
    contacts = {v:required.intersection(cube.NEAR[v]) for v in universe}
    saturated = {v for v in required if len(contacts[v])==2}
    allowed = required | {v for v in universe-required
                          if len(contacts[v])<=2 and not contacts[v].intersection(saturated)}
    reached = {min(required)}
    todo = deque(reached)
    while todo:
        v = todo.popleft()
        for u in cube.NEAR[v]:
            if u in allowed and u not in reached:
                reached.add(u)
                todo.append(u)
    assert required<=reached
    return reached


def cases(seed, dim, path, trim, width, stride):
    last=len(path)-trim-width
    starts=sorted({*range(trim,last+1,stride),last})
    for start in starts:
        intervals=blocks(len(path),trim,start,width)
        yield dict(id=f"{seed}-t{trim}-w{width}-s{start}",seed=seed,dimension=dim,
                   path=path,blocks=intervals,target=len(path),trim=trim,start=start,width=width)


def encode(path, required, loss, target, dim):
    # Keep the established degree model and fix vertices eliminated by the
    # dimension, the saturated mandatory vertices, and graph connectivity.
    f, xs = cube.formula(path,required,loss,target)
    possible=possibilities(dim,required)
    for v,x in xs.items():
        if v not in possible:
            f.clauses.append([-x])
    return f,xs


def solve(job, seconds, loss=None):
    path,dim=job["path"],job["dimension"]
    required={path[i] for lo,hi in job["blocks"] for i in range(lo,hi+1)}
    target=job["target"]
    f,xs=encode(path,required,loss,target,dim)
    folder=HERE/"decisions"; folder.mkdir(exist_ok=True)
    file=folder/(job["id"]+".json")
    fields={k:v for k,v in job.items() if k!="path"}
    with TemporaryDirectory() as tmp:
        work=Path(tmp);cnf=work/"case.cnf";trace=work/"trace.lrat"
        base=f.save(cnf)
        old=json.loads(file.read_bytes()) if file.exists() else {}
        if old and old["base_sha256"]!=base:
            raise ValueError("Saved decision uses a different formula")
        if old.get("status") in ("witness","excluded"):
            return old
        cuts=old.get("cycles",[])
        for c in cuts:
            f.clauses.append(cube.cycle_clause(c,required,xs))
        while True:
            digest=f.save(cnf)
            row=dict(**fields,base_sha256=base,cnf_sha256=digest,cycles=list(cuts),status="open",seconds=seconds)
            cube.store(file,row)
            trace.unlink(missing_ok=True)
            try:
                proc=subprocess.run([str(cube.G.SOLVER),"-q","--seed=1","--lrat","--no-binary",str(cnf),str(trace)],
                                    capture_output=True,timeout=seconds)
            except subprocess.TimeoutExpired:
                return row
            if proc.returncode==20:
                tools=cube.rebuild.masks.compilers(work)
                row.update(status="excluded",**cube.certificate(f,cnf,trace,work,tools,digest,folder))
                cube.store(file,row)
                return row
            assert proc.returncode==10
            model={int(w) for line in proc.stdout.splitlines() if line.startswith(b"v ") for w in line.split()[1:]}
            selected=required|{v for v,x in xs.items() if x in model}
            for group in cube.parts(selected):
                if all(len(selected.intersection(cube.NEAR[v]))==2 for v in group):
                    c=sorted(group);cuts.append(c);f.clauses.append(cube.cycle_clause(c,required,xs))
                elif required<=set(group) and len(group)>target:
                    witness=cube.order(group)
                    assert max(witness)<1<<dim
                    row.update(status="witness",length=len(witness)-1,path=witness)
                    cube.store(file,row)
                    return row
            assert len(cuts)>len(row["cycles"])


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("seed");ap.add_argument("trim",type=int);ap.add_argument("width",type=int)
    ap.add_argument("stride",type=int);ap.add_argument("seconds",type=int)
    args=ap.parse_args()
    dim,path=donors()[args.seed]
    for job in cases(args.seed,dim,path,args.trim,args.width,args.stride):
        row=solve(job,args.seconds)
        print(job["id"],row["status"],row.get("length"),flush=True)
        if dim==9 and row.get("length",0)>=192:
            break
