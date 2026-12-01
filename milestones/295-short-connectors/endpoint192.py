"""Exhaustive stop-or-extend branches for one specified shortest middle at 192 edges."""
import argparse
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from face192 import HERE, NEAR, ProofVolumes, allowed_and_bound, closure, formula, partition

OUT=HERE/"endpoint192.jsonl"
DECIDED={"capacity","excluded"}


def read_latest(file):
    if not file.exists():
        return {}
    return {r["id"]:r for r in map(json.loads,file.read_bytes().splitlines())}


def branches(p,stops):
    pins=set(p)
    options=[]
    for side,tip in enumerate((p[0],p[-1])):
        if not stops[side]:
            choices=sorted(v for v in NEAR[tip]-pins if NEAR[v]&pins=={tip})
            options.append((len(choices),side,choices))
    if not options:
        return []
    _,side,choices=min(options)
    after=list(stops)
    after[side]=True
    # At a specified end, every completion stops or chooses a single next vertex.
    result=[("s",p,tuple(after))]
    for v in choices:
        q=[v]+p if side==0 else p+[v]
        result.append((str(v),q,stops))
    return result


def index(root,trace):
    return root+"/"+"/".join(trace)


def root_key(args,cat,source):
    if args.key is not None:
        assert args.key in cat
        return args.key
    if args.rank is not None:
        return sorted(cat)[args.rank]
    if args.bridge is not None:
        result=[k for k,c in cat.items() if any(o["pair"]=="88-forward-reverse" and
                o["interior"]==[args.bridge] for o in c["occurrences"])]
        assert len(result)==1
        return result[0]
    def priority(k):
        for o in cat[k]["occurrences"]:
            if o["pair"]=="88-forward-reverse" and o["interior"] in ([48],[305]):
                return (0,o["interior"][0],k)
        return (1,0,k)
    keys=sorted((k for k,r in source.items() if r["status"]=="open"),key=priority)
    return keys[args.open_index or 0]


def source_geometry(p,stops):
    # Orient a single stopped endpoint last, as required by allowed_and_bound.
    orient=p[::-1] if stops==(True,False) else p
    possible,reach=allowed_and_bound(orient,any(stops))
    cap,faces=partition(possible-set(p))
    forest=len(p)-1+cap
    return possible,faces,dict(reach_edge_upper=reach,face_edge_upper=forest,edge_upper=min(reach,forest))


def decide(root,trace,p,stops,seconds,work,tools,pack):
    key=index(root,trace)
    job=dict(id=key,root=root,trace=list(trace),stops=list(stops),dimension=9,target=192,
             blocks=[(0,len(p)-1)],seconds=seconds)
    assert len(p)<193
    if all(stops):
        return dict(**job,status="capacity",edge_upper=len(p)-1)
    possible,faces,bounds=source_geometry(p,stops)
    job.update(bounds)
    if bounds["edge_upper"]<192:
        return dict(**job,status="capacity")
    def exact(path,pins,dim,target):
        assert path==p and set(path)==pins and dim==9 and target==192
        return formula(path,possible,faces)
    with patch.object(closure.degree_model,"formula",exact):
        r=closure.decision(dict(job,path=p),seconds,work,tools,pack)
    if r["status"]=="witness":
        q=r["path"]
        closure.cube.verify(q)
        assert len(q)==193 and set(p)<=set(q)
        assert all(not stopped or v in (q[0],q[-1]) for stopped,v in zip(stops,(p[0],p[-1])))
    return r


def run(args,cat):
    original=read_latest(HERE/"geodesic-face192.jsonl")
    key=root_key(args,cat,original)
    if key in original and original[key]["status"] in {"excluded","capacity","witness"}:
        print("directly decided",key,original[key]["status"])
        return
    p=cat[key]["path"]
    assert 1<=args.depth<=192-len(p) and args.jobs>=0 and args.seconds>0
    print("root",key,"rank",sorted(cat).index(key),"occurrence",cat[key]["occurrences"],flush=True)
    # The unsplit root was already attempted directly. Begin at its first partition.
    queue=deque([((step,),q,flags) for step,q,flags in branches(p,(False,False))])
    rows=read_latest(OUT)
    n=0
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        pack=ProofVolumes(HERE/"endpoint192-proofs.zip")
        while queue:
            trace,p,stops=queue.popleft()
            id_=index(key,trace)
            row=rows.get(id_)
            if row and row["status"]=="witness":
                return
            if row and row["status"] in DECIDED:
                continue
            retry=row is not None and args.retry and len(trace)==args.depth
            if row is None or retry:
                if n>=args.jobs:
                    # Open siblings already in the tree may lead to unvisited descendants,
                    # but the requested budget forbids any further fresh decisions.
                    break
                row=decide(key,trace,p,stops,args.seconds,work,tools,pack)
                with OUT.open("a",encoding="utf8") as f:
                    print(json.dumps(row,separators=(",",":")),file=f)
                rows[id_]=row; n+=1
                print("/".join(trace),row["status"],flush=True)
                if row["status"]=="witness":
                    return
            if row["status"]=="open" and len(trace)<args.depth:
                queue.extend((trace+(s,),q,st) for s,q,st in branches(p,stops))
    print("new decisions",n,flush=True)


def verification(cat):
    # Keep this verifier separate so existing bulk-audit block signatures stay stable.
    spec=spec_from_file_location("audit_endpoint_helpers",HERE/"audit.py")
    audit=module_from_spec(spec);spec.loader.exec_module(audit)
    rows=read_latest(OUT)
    roots=sorted({r["root"] for r in rows.values()})
    summary={}
    with TemporaryDirectory() as tmp:
        work=Path(tmp); checker=closure.cube.rebuild.masks.compilers(work)[0]
        for root in roots:
            assert root in cat
            observed={k for k,r in rows.items() if r["root"]==root}
            visited=set()
            counts=Counter()
            frontier=[]
            def check(trace,p,stops):
                key=index(root,trace)
                if trace:
                    if key not in rows:
                        frontier.append("/".join(trace))
                        return False
                    visited.add(key)
                    r=rows[key]
                    assert r["trace"]==list(trace) and r["stops"]==list(stops)
                    assert r["id"]==key and r["root"]==root and r["target"]==192 and r["dimension"]==9
                    assert r["blocks"]==[[0,len(p)-1]]
                    audit.path_valid(p)
                    if all(stops):
                        assert r["status"]=="capacity" and r["edge_upper"]==len(p)-1<192
                    else:
                        orient=p[::-1] if stops==(True,False) else p
                        allowed,reach=audit.outside(orient,any(stops))
                        cap,faces=audit.check_faces(p,allowed)
                        assert r["reach_edge_upper"]==reach and r["face_edge_upper"]==cap
                        assert r["edge_upper"]==min(cap,reach)
                        if r["status"]=="capacity":
                            assert r["edge_upper"]<192
                        else:
                            f,x=formula(p,allowed,faces)
                            audit.verify_decision(r,p,False,"face192",work,checker,f,x)
                            if r["status"]=="witness":
                                q=r["path"]
                                assert all(not stop or v in (q[0],q[-1]) for stop,v in zip(stops,(p[0],p[-1])))
                    counts[r["status"]]+=1
                kids=branches(p,stops)
                choices=[]
                for side,tip in enumerate((p[0],p[-1])):
                    if not stops[side]:
                        candidates={v for v in range(512) if v not in p and (v^tip).bit_count()==1
                                    and sum((u^v).bit_count()==1 for u in p)==1}
                        choices.append((len(candidates),side,candidates))
                if choices:
                    _,side,candidates=min(choices)
                    assert {k for k,_,_ in kids}=={"s"}|{str(v) for v in candidates}
                    for step,q,flags in kids:
                        if step=="s":
                            assert q==p and flags[side] and flags[1-side]==stops[1-side]
                        else:
                            v=int(step)
                            assert flags==stops and q==([v]+p if side==0 else p+[v])
                else:
                    assert not kids
                subdivided=any(index(root,trace+(step,)) in observed for step,_,_ in kids)
                if trace and not subdivided:
                    if rows[key]["status"] in DECIDED:
                        return True
                    frontier.append("/".join(trace))
                    return False
                # Verify every retained child even if a later retry settled its parent.
                # Covering every legal child excludes its parent.
                checkpoint=len(frontier)
                excluded=[check(trace+(s,),q,st) for s,q,st in kids]
                if trace and rows[key]["status"] in DECIDED:
                    del frontier[checkpoint:]
                    return True
                return bool(excluded) and all(excluded)
            covered=check((),cat[root]["path"],(False,False))
            assert visited==observed
            assert not (covered and counts["witness"])
            summary[root]=dict(occurrences=cat[root]["occurrences"],decisions=dict(counts),covered=covered,
                               unresolved_frontier=[] if covered else frontier)
            print(cat[root]["occurrences"],counts,"closed",covered,flush=True)
    (HERE/"endpoint192-audit.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf8")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=["decide","verify"])
    choose=parser.add_mutually_exclusive_group()
    choose.add_argument("--bridge",type=int,choices=[48,305])
    choose.add_argument("--key")
    choose.add_argument("--rank",type=int)
    choose.add_argument("--open-index",type=int)
    parser.add_argument("--jobs",type=int,default=16)
    parser.add_argument("--depth",type=int,default=2)
    parser.add_argument("--seconds",type=float,default=3)
    parser.add_argument("--retry",action="store_true")
    args=parser.parse_args()
    cat=json.loads((HERE/"connectors.json").read_bytes())["classes"]
    if args.mode=="verify":
        verification(cat)
    else:
        run(args,cat)

if __name__=="__main__":
    main()
