"""Screen and decide exact 192-edge completions of all shortest connector middles."""
import argparse
from collections import Counter
import json
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from face_partition import HERE, NEAR, ProofVolumes, allowed_and_bound, closure, forest_cap, partition, positions, small_cycles


def formula(path, possible, faces):
    pins=set(path)
    f=closure.cube.G.Formula()
    x={v:f.variable() for v in sorted(possible-pins)}
    ends=[[],[]]
    for v in sorted(possible):
        old=len(NEAR[v]&pins)
        ns=[x[w] for w in sorted(NEAR[v]) if w in x]
        off=[-x[v]] if v in x else []
        for group in combinations(ns,3-old):
            f.clauses.append(off+[-a for a in group])
        if old==2:
            continue
        e=f.variable()
        ends[v.bit_count()%2].append(e)
        if v in x:
            f.clauses.append([-e,x[v]])
        for group in combinations(ns,2-old):
            f.clauses.append([-e]+[-a for a in group])
        if old==1:
            f.clauses.append(off+[e]+ns)
        else:
            f.clauses.append(off+ns)
            for u in ns:
                f.clauses.append(off+[e,-u]+[w for w in ns if w!=u])
    # If large_even is true the even class has 97 vertices and both endpoints.
    large_even=f.variable()
    for side,large in enumerate((large_even,-large_even)):
        lits=[a for v,a in x.items() if v.bit_count()%2==side]
        # Adding one phantom vertex to the small class equalises populations at 97.
        lits.append(-large)
        need=97-sum(v.bit_count()%2==side for v in pins)
        f.at_most(lits,need)
        f.at_most([-a for a in lits],len(lits)-need)
        ep=ends[side]
        f.at_most(ep,2)
        for e in ep:
            f.clauses.append([large,-e])
        count=closure.cube.thresholds(f,ep,2)
        f.clauses.append([-large]+count[1:2])
    deficit=[]
    for full,bits,cap in faces:
        inds=list(positions(bits))
        lits=[x[full[i]] for i in inds]
        counts=closure.cube.thresholds(f,lits,cap+1)
        if cap<len(lits):
            f.clauses.append([-counts[cap]])
            for i,lit in zip(inds,lits):
                cap_without=forest_cap(bits^(1<<i))
                if cap_without<cap:
                    f.clauses.append([-counts[cap_without],lit])
        deficit.extend(-t for t in counts[:cap])
    f.at_most(deficit,len(deficit)-(193-len(pins)))
    for cycle in small_cycles(9,possible):
        f.clauses.append([-x[v] for v in sorted(cycle) if v in x])
    return f,x


def geometry(path):
    possible,reach=allowed_and_bound(path,False)
    cap,faces=partition(possible-set(path))
    forest=len(path)-1+cap
    return possible,faces,dict(reach_edge_upper=reach,face_edge_upper=forest,edge_upper=min(reach,forest))


def profile(cases):
    out=HERE/"geodesic-face-bounds.jsonl"
    known={r["id"]:r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    with out.open("a",encoding="utf8") as log:
        for k,case in cases.items():
            if k not in known:
                _,_,bounds=geometry(case["path"])
                r=dict(id=k,**bounds)
                print(json.dumps(r,separators=(",",":")),file=log,flush=True)
                known[k]=r
    assert known.keys()==cases.keys()
    histogram=Counter(r["edge_upper"] for r in known.values())
    print("edge upper bound histogram",sorted(histogram.items()),flush=True)
    return known


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=["profile","decide","bridge"])
    parser.add_argument("--lo",type=int,default=0)
    parser.add_argument("--hi",type=int,default=24)
    parser.add_argument("--seconds",type=float,default=6)
    args=parser.parse_args()
    cases=json.loads((HERE/"connectors.json").read_bytes())["classes"]
    if args.mode=="bridge":
        ids=[k for k,r in cases.items() if r["archived_190"]]
        assert len(ids)==1
    else:
        prof=profile(cases)
        if args.mode=="profile":
            return
        ids=sorted(cases,key=lambda k:(prof[k]["edge_upper"],k))[args.lo:args.hi]
    out=HERE/"geodesic-face192.jsonl"
    known={r["id"]:r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    volumes=ProofVolumes(HERE/"geodesic-face192-proofs.zip")
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        for k in ids:
            if known.get(k,{}).get("status") in ("witness","capacity","excluded"):
                continue
            p=cases[k]["path"]
            possible,faces,bounds=geometry(p)
            job=dict(id=k,path=p,dimension=9,target=192,blocks=[(0,len(p)-1)],**bounds)
            if bounds["edge_upper"]<192:
                row={name:v for name,v in job.items() if name!="path"}
                row["status"]="capacity"
            else:
                def exact(path,pins,dim,target):
                    assert dim==9 and target==192 and set(path)==pins
                    return formula(path,possible,faces)
                with patch.object(closure.degree_model,"formula",exact):
                    row=closure.decision(job,args.seconds,work,tools,volumes)
            if row["status"]=="witness":
                q=row["path"]
                closure.cube.verify(q)
                assert len(q)==193 and set(p)<=set(q)
            with out.open("a",encoding="utf8") as log:
                print(json.dumps(row,separators=(",",":")),file=log)
            print(k[:16],bounds["edge_upper"],row["status"],flush=True)
            if row["status"]=="witness":
                break


if __name__=="__main__":
    main()
