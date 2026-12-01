"""Seek longer snakes with fixed facet occupancy and certified donor exclusions."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT=Path(__file__).resolve().parent
PREV=ROOT.parent/"297-bridge-48"
sys.path.insert(0,str(PREV))
import face_rebuild as faces
from face_audit import propagate,prior
from patch_audit import bank,valid
from patch_sat import capacity,short_cycles


def read(p):return json.loads(p.read_bytes())


def previous():
    old=read(PREV/"face-archive-audit.json")["decisions"]
    return {int(k.split("-")[0]) for k,r in old.items() if r["status"]=="excluded"}|set(map(int,read(PREV/"face-transfers-audit.json")["classes"]))


def donor_images(i,groups,bank,maps):
    rep,axis,side=groups[i][0]
    dst=[j for j in range(9) if j!=axis]
    for (name,a,s),(shift,mapping) in zip(groups[i],maps[i]):
        src=[j for j in range(9) if j!=a]
        def image(v):
            u=sum((((v>>src[b])&1)^((shift>>b)&1))<<dst[j] for j,b in enumerate(mapping))
            return u|((((v>>a)&1)^s^side)<<axis)
        q=list(map(image,bank[name][1]))
        assert {v for v in q if v>>axis&1==side}=={v for v in bank[rep][1] if v>>axis&1==side}
        yield q


@lru_cache(maxsize=8192)
def cap(mask,weights):
    return capacity(mask,weights)


@lru_cache(maxsize=1024)
def projection(dirs):
    return tuple(sum(((v>>a)&1)<<j for j,a in enumerate(dirs)) for v in range(512))


def partitions(optional,pins,a):
    costs={v:len(set(faces.closure.cube.NEAR[v])&pins) for v in optional}
    candidates=[]
    for dirs in combinations([j for j in range(9) if j!=a],4):
        m=sum(1<<j for j in dirs);project=projection(dirs);groups=defaultdict(list)
        for v in optional:groups[v&~m].append(v)
        blocks=[]
        for base,sites in sorted(groups.items()):
            sites.sort()
            bits=sum(1<<project[v] for v in sites);weights=[0]*16
            for v in sites:weights[project[v]]=costs[v]
            top=cap(bits,tuple(weights))
            blocks.append((sites,top))
        candidates.append((sum(top for _,top in blocks),dirs,blocks))
    return sorted(candidates)[:2]


def make(i,groups,bank,maps,auditing):
    name,axis,side=groups[i][0]
    path=bank[name][1]
    region=propagate if auditing else faces.region
    pins,possible,tips,isol=region(9,path,[],axis,side)
    assert pins<=set(path)<=possible
    opt=possible-pins
    cubes=partitions(opt,pins,axis)
    cap_total=len(pins)+cubes[0][0]-1
    job=dict(id=str(i),dimension=9,target=192,axis=axis,side=side,source=name,
             path=sorted(pins),blocks=[[0,len(pins)-1]],packing_upper=cap_total)
    with patch.object(faces.closure.degree_model,"possibilities",return_value=possible):
        f,x=faces.closure.degree_model.formula(job["path"],pins,9,192)
    bit=1<<axis
    copies={v^bit for v in tips}
    budget=2-len(isol)-len(copies-possible)
    assert budget>=0
    f.at_most([-x[v] for v in sorted(copies&x.keys())],budget)
    for _,dirs,blocks in cubes:
        deficit=[]
        for sites,upper in blocks:
            if auditing:
                for extra in combinations(sites,upper+1):
                    s=set(extra)
                    assert (any(sum(w in (pins|s) for w in faces.closure.cube.NEAR[v])>2 for v in s)
                            or any(all(len(set(faces.closure.cube.NEAR[v])&set(comp))==2 for v in comp)
                                   for comp in faces.closure.cube.parts(s)))
            ranks=faces.closure.cube.thresholds(f,[x[v] for v in sites],upper+1)
            if upper<len(sites):f.clauses.append([-ranks[upper]])
            deficit.extend(-u for u in ranks[:upper])
        if cap_total>=192:f.at_most(deficit,len(deficit)-(193-len(pins)))
    graph={v:set(faces.closure.cube.NEAR[v])&opt for v in opt}
    for j,component in enumerate(faces.closure.cube.parts(pins)):
        tag=-j-1
        graph[tag]=set()
        for w in component:
            for v in set(faces.closure.cube.NEAR[w])&opt:
                if v in graph[tag]:f.clauses.append([-x[v]])
                graph[tag].add(v);graph[v].add(tag)
    for cyc in short_cycles(graph):
        if auditing:
            assert any(sum(len(set(faces.closure.cube.NEAR[v])&set(c)) for v in c)>=2*len(c)
                       for c in faces.closure.cube.parts(pins|set(cyc)))
        f.clauses.append([-x[v] for v in cyc])
    clauses=set()
    for donor in donor_images(i,groups,bank,maps):
        D=set(donor)
        assert pins<=D<=possible
        for s in range(8,137,16):
            selected=set(donor[8:s]+donor[s+48:184])
            assert len(selected)==128
            clauses.add(tuple(-x[v] for v in sorted(selected-pins)))
        for j in range(9):
            if j==axis:continue
            for val in range(2):
                sites=sorted(v for v in opt if (v>>j)&1==val)
                clauses.add(tuple((-1 if v in D else 1)*x[v] for v in sites))
    job["donor_clauses"]=len(clauses)
    blocked=() in clauses
    f.clauses.extend(map(list,sorted(clauses)))
    return job,f,x,blocked


def main(args):
    groups=read(PREV/"faces-archive.json");maps=read(PREV/"face-archive-isometries.json")["maps"]
    donors=bank("archive");closed=previous()
    out=ROOT/"facets.jsonl"
    old=faces.latest(out)
    if args.audit:ids=[int(k) for k,r in old.items() if r["status"]!="open"]
    else:
        ids=[i for i,g in enumerate(groups) if i not in closed and (not args.donor or any(v[0] in args.donor for v in g))]
        if args.ids:ids=[int(k) for k in args.ids.split(",") if int(k) in ids]
        else:ids.sort(key=lambda i:(-len(groups[i]),i))
        ids=[i for i in ids if str(i) not in old or args.retry and old[str(i)]["status"]=="open"]
    ids=ids[args.start:None if args.count is None else args.start+args.count]
    print("classes",len(ids),flush=True)
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=faces.closure.cube.rebuild.masks.compilers(work)
        pack=faces.ProofVolumes(ROOT/"facets-proofs.zip")
        checked={}
        for i in ids:
            job,f,x,blocked=make(i,groups,donors,maps,args.audit)
            status="donor-obstruction" if blocked else "capacity" if job["packing_upper"]<192 else None
            if args.audit:
                r=old[str(i)]
                assert all(r[k]==v for k,v in job.items() if k!="path")
                if status:assert r["status"]==status
                else:
                    for cyc in r["cycles"]:
                        assert len(cyc)==len(set(cyc)) and all(len(set(faces.closure.cube.NEAR[v])&set(cyc))==2 for v in cyc)
                    with patch.object(prior,"HERE",ROOT):prior.verify_decision(r,job["path"],False,"at-least",work,tools[0],f,x)
                checked[i]=r["status"]
            else:
                if status:r={k:v for k,v in job.items() if k!="path"}|dict(status=status)
                else:
                    with patch.object(faces.closure.degree_model,"formula",return_value=(f,x)):
                        r=faces.closure.decision(job,args.seconds,work,tools,pack)
                with out.open("a",encoding="utf8") as stream:print(json.dumps(r,separators=(",",":")),file=stream)
            if r["status"]=="witness":
                q=r["path"];valid(q,9);name,a,s=groups[i][0]
                assert len(q)>=193 and {v for v in q if v>>a&1==s}=={v for v in donors[name][1] if v>>a&1==s}
                print("witness",i,len(q)-1,flush=True);break
            print(i,r["status"],job["packing_upper"],len(x),len(groups[i]),flush=True)
        if args.audit:(ROOT/"facets-audit.json").write_text(json.dumps(checked)+"\n",encoding="utf8")


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--ids");ap.add_argument("--donor",action="append")
    ap.add_argument("--count",type=int);ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--seconds",type=float,default=2)
    ap.add_argument("--retry",action="store_true");ap.add_argument("--audit",action="store_true")
    main(ap.parse_args())
