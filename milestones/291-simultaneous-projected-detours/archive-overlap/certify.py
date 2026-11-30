"""Independent vertex-set proof for each archive donor with up to three omitted vertices."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_STORED, ZipFile
import json
import subprocess
import sys
from search import HERE, inputs, verify
sys.path.insert(0,str(HERE.parent/"full-cube"))
from anchor_set import G, NEAR, certificate, cycle_clause, formula, order, parts, rebuild, store


def local_clauses(f, xs, path, cap):
    # If an outside vertex is taken, every still-saturated old neighbour
    # requires a loss on its triple. Any cap+1 disjoint triples suffice.
    old = {v:i for i,v in enumerate(path)}
    for v in sorted(set(range(512))-set(path)):
        contacts = sorted(old[w] for w in NEAR[v] if w in old)
        if len(contacts)>cap+2:
            f.clauses.append([-xs[v]])
            continue
        count = 0
        last = -1
        for i in contacts:
            if i in (0,len(path)-1) or i-1<=last:
                continue
            count += 1
            last = i+1
        if count>cap:
            f.clauses.append([-xs[v]])


def certify(tag,path,cap,seconds,root,scratch,tools,pack):
    f,x = formula(path,set(),cap,192)
    local_clauses(f,x,path,cap)
    base = f.save(scratch/"instance.cnf")
    cuts = []
    while True:
        cnf, trace = scratch/"instance.cnf",scratch/"proof.lrat"
        digest=f.save(cnf)
        trace.unlink(missing_ok=True)
        row=dict(donor=tag,cap=cap,target=192,cycles=list(cuts),base_sha256=base,cnf_sha256=digest)
        try:
            solver=subprocess.run([str(G.SOLVER),"-q","--seed=1","--lrat","--no-binary",str(cnf),str(trace)],
                                  capture_output=True,timeout=seconds)
        except subprocess.TimeoutExpired:
            return dict(**row,status="open")
        if solver.returncode==20:
            result=certificate(f,cnf,trace,scratch,tools,digest,root)
            pf=root/result["proof"]
            if pf.name not in pack.NameToInfo:
                pack.write(pf,pf.name)
            pf.unlink()
            result["proof"]=pf.name
            return dict(**row,status="excluded",**result)
        assert solver.returncode==10
        true={int(w) for line in solver.stdout.splitlines() if line.startswith(b"v ") for w in line.split()[1:]}
        selected={v for v,var in x.items() if var in true}
        before=len(cuts)
        for group in parts(selected):
            if all(len(selected.intersection(NEAR[v]))==2 for v in group):
                cycle=sorted(group)
                cuts.append(cycle)
                f.clauses.append(cycle_clause(cycle,set(),x))
            elif len(group)>=193 and len(set(path)-set(group))<=cap:
                witness=order(group)
                verify(witness)
                return dict(**row,status="witness",path=witness)
        assert len(cuts)>before


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("start",type=int);ap.add_argument("stop",type=int)
    ap.add_argument("seconds",type=int)
    args=ap.parse_args()
    bank={tag:p for tag,dim,p in inputs() if tag.startswith("191-")}
    dest=HERE/"certificates"
    dest.mkdir(exist_ok=True)
    with TemporaryDirectory() as work:
        scratch=Path(work)
        tools=rebuild.masks.compilers(scratch)
        for i in range(args.start,args.stop):
            tag=f"191-{i}";file=dest/(tag+".json")
            if file.exists() and json.loads(file.read_bytes())["status"]!="open":
                continue
            with ZipFile(dest/f"proofs-{i//12:02d}.zip","a",ZIP_STORED) as pack:
                row=certify(tag,bank[tag],3,args.seconds,dest,scratch,tools,pack)
            store(file,row)
            print(tag,row["status"],len(row["cycles"]),flush=True)
            if row["status"]=="witness":
                break
