"""Verify Round 295 geometric records, exact formulae, witnesses and LRAT evidence."""
import argparse
from collections import Counter, defaultdict, deque
from fnmatch import fnmatch
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory
from types import ModuleType
import sys
from unittest.mock import patch
from zipfile import ZipFile

from tail_partition import HERE, NEAR, closure, parent
import face_partition
import face192
import repair


def read(name):
    return json.loads((HERE/name).read_bytes())


def latest(file):
    return {r["id"]:r for r in map(json.loads,file.read_bytes().splitlines())}


def shape(p):
    word=[(u ^ v).bit_length()-1 for u,v in zip(p,p[1:])]
    def norm(w):
        ids={}
        return "".join(str(ids.setdefault(i,len(ids))) for i in w)
    return min(norm(word),norm(word[::-1]))


def path_valid(p):
    assert len(p)==len(set(p)) and all(0<=v<512 for v in p)
    for i,v in enumerate(p):
        for j in range(i):
            assert ((v^p[j]).bit_count()==1) == (j==i-1)


def oriented(pair,seed):
    a,b=[seed[lo:hi+1] for lo,hi in pair["blocks"]]
    return (a if pair["left_order"]=="forward" else a[::-1],
            b if pair["right_order"]=="forward" else b[::-1])


def geometry(cat,bank):
    seed=bank["changed-9"][1]
    priors=[read("../294-wider-free-block/"+f) for f in
            ("middles.json","short-middles.json","changed-middles.json")]
    previous=[priors[0],priors[1]["classes"],priors[2]]
    expected={f"{s}-{x}-{y}" for s in (28,40,52,64,76,88)
              for x in ("forward","reverse") for y in ("forward","reverse")}
    assert set(cat["pairs"])==expected
    paths=defaultdict(set)
    for k,e in cat["classes"].items():
        assert shape(e["path"])==k
        path_valid(e["path"])
        assert tuple(e[a] for a in ("archived_191","archived_190","changed_corner"))==tuple(k in d for d in previous)
        for o in e["occurrences"]:
            pair=cat["pairs"][o["pair"]]
            a,b=oriented(pair,seed)
            inner=tuple(o["interior"])
            assert inner not in paths[o["pair"]]
            paths[o["pair"]].add(inner)
            full=a+list(inner)+b
            assert shape(full)==k
            path_valid(full)
            assert len(inner)+1==pair["distance"]
    for name,rec in cat["pairs"].items():
        a,b=oriented(rec,seed)
        s,t=a[-1],b[0]
        assert name==f'{rec["start"]}-{rec["left_order"]}-{rec["right_order"]}' and rec["ports"]==[s,t]
        assert rec["blocks"]==[[16,rec["start"]-1],[rec["start"]+80,175]]
        pins=set(a+b)
        interior=pins-{s,t}
        ok={s,t}|{v for v in range(512) if v not in pins and NEAR[v].isdisjoint(interior)}
        assert len(ok)==rec["allowed_vertices"]
        dist={s:0}; ways={s:1}; todo=deque([s])
        while todo:
            v=todo.popleft()
            for w in NEAR[v]&ok:
                if w not in dist:
                    dist[w]=dist[v]+1; ways[w]=0; todo.append(w)
                if dist[w]==dist[v]+1:
                    ways[w]+=ways[v]
        assert dist.get(t)==rec["distance"] and ways.get(t,0)==len(paths[name])==rec["connectors"]
    return dict(pairs=len(expected),shortest_paths=sum(map(len,paths.values())),shapes=len(cat["classes"]))


def donor_tail(bank,run,tail,m):
    if not tail:
        return
    n=m.get("anchor_vertices",len(run))
    p=bank[m["donor"]][1]
    i=m["anchor_index"]; perm=m["perm"]; shift=m["translation"]
    assert sorted(perm)==list(range(9)) and 0<=shift<512 and 1<=n<=len(run)
    part=p[i-len(tail):i+n][::-1] if m["reverse"] else p[i:i+n+len(tail)]
    image=[shift ^ sum(1<<perm[j] for j in range(9) if v&(1<<j)) for v in part]
    assert image==run[-n:]+tail


def arms(file,cat,bank):
    seed=bank["changed-9"][1]
    records={r["pair"]:r for r in map(json.loads,file.read_bytes().splitlines())}
    wins=[]
    for key,r in records.items():
        a,b=oriented(cat["pairs"][key],seed)
        decisions=r["decisions"]
        available={s:tuple(x["interior"]) for s,c in cat["classes"].items()
                   for x in c["occurrences"] if x["pair"]==key}
        assert len(decisions)==len(available) and {d["shape"] for d in decisions}==set(available)
        for d in decisions:
            assert tuple(d["interior"])==available[d["shape"]]
            assert d["edges"]==len(a)+len(b)+len(d["interior"])-1+sum(d["tail_lengths"])
        w=r["best"]
        p=w["path"]; path_valid(p)
        assert len(p)-1==w["edges"]==max(d["edges"] for d in decisions)
        assert any(all(d[k]==w[k] for k in ("shape","edges","tail_lengths","interior")) for d in decisions)
        l,t=w["tail_lengths"]
        assert p[l:len(p)-t]==a+w["interior"]+b
        for run,arm,m in zip((a[::-1],b),(p[:l][::-1],p[len(p)-t:]),w["donor_maps"]):
            donor_tail(bank,run,arm,m)
        wins.append(w["edges"])
    return dict(pairs=len(records),maximum=max(wins,default=None))


def prefix_data(n,cat,bank):
    reps=read(f"prefix{n}.json")
    a,b=oriented(cat["pairs"]["88-forward-reverse"],bank["changed-9"][1])
    for k,r in reps.items():
        path_valid(r["path"])
        assert shape(r["path"])==k
        for example in r["examples"]:
            t=example["tail"]; left=example["side"]=="left"; mid=a+[example["bridge"]]+b
            assert len(t)==n and example["bridge"] in (48,305)
            q=t[::-1]+mid if left else mid+t
            assert shape(q)==k
            path_valid(q)
            donor_tail(bank,a[::-1] if left else b,t,example["source"])
    return reps


def outside(p,stopped):
    pins=set(p)
    tips=[p[0]] if stopped else [p[0],p[-1]]
    allowed={v for v in range(512) if v not in pins and
             (not (NEAR[v]&pins) or NEAR[v]&pins in [{t} for t in tips])}
    by_tip=[]
    for t in tips:
        groups=[set()]
        todo=set(NEAR[t]&allowed)
        while todo:
            root=next(iter(todo)); comp={root}; stack=[root]
            for u in stack:
                for v in (NEAR[u]&allowed)-comp:
                    comp.add(v); stack.append(v)
            todo-=comp
            groups.append(comp)
        by_tip.append(groups)
    reach=pins.union(*(g for slot in by_tip for g in slot))
    upper=0
    from itertools import product
    for choices in product(*by_tip):
        vs=pins.union(*choices)
        count=sum(v.bit_count()%2 for v in vs)
        upper=max(upper,min(len(vs),2*min(count,len(vs)-count)+1)-1)
    return reach,upper


@lru_cache(maxsize=1)
def face_table():
    # Independent recurrence over all 65,536 subsets of a four-face.
    # A mask is valid precisely when it has no degree three and no cyclic component.
    answer=[0]*65536
    for mask in range(1,65536):
        vertices=[i for i in range(16) if mask>>i&1]
        adj={v:{v^(1<<j) for j in range(4) if mask & (1<<(v^(1<<j)))} for v in vertices}
        leaves=[u for u in vertices if len(adj[u])<=1]
        removed=set(leaves)
        for u in leaves:
            for v in adj[u]-removed:
                if len(adj[v]-removed)<=1:
                    removed.add(v); leaves.append(v)
        if len(removed)==len(vertices) and max(map(len,adj.values()))<=2:
            answer[mask]=len(vertices)
        else:
            answer[mask]=max(answer[mask^(1<<v)] for v in vertices)
    return answer


def check_faces(p,allowed):
    optional=allowed-set(p)
    total,faces=face_partition.partition(optional)
    used=set()
    for full,mask,cap in faces:
        active={v for i,v in enumerate(full) if mask & (1<<i)}
        assert not used&active and active<=optional
        assert cap==face_table()[mask]
        assert len(full)==len(set(full))==16
        assert all(((u^v).bit_count()==1)==((i^j).bit_count()==1)
                   for i,u in enumerate(full) for j,v in enumerate(full))
        used|=active
    assert used==optional and total==sum(z[2] for z in faces)
    return len(p)-1+total,faces


def replay(r,p,stopped,mode,work,checker):
    allowed,upper=outside(p,stopped)
    if mode.startswith("face"):
        cap,faces=check_faces(p,allowed)
        assert r["face_edge_upper"]==cap
        upper=min(upper,cap)
    if "edge_upper" in r:
        assert r["edge_upper"]==upper
    target=r["target"]
    if r["status"]=="capacity":
        assert upper<target
        return
    assert r["dimension"]==9 and r["blocks"]==[[0,len(p)-1]]
    if mode=="face191":
        f,x=face_partition.formula(p,allowed,faces,target)
    elif mode=="face192":
        assert target==192
        f,x=face192.formula(p,allowed,faces)
    else:
        with patch.object(closure.degree_model,"possibilities",return_value=allowed):
            f,x=closure.degree_model.formula(p,set(p),9,target)
        if mode=="repair":
            f.at_most(list(x.values()),target+1-len(p))
    verify_decision(r,p,stopped,mode,work,checker,f,x)


def verify_decision(r,p,stopped,mode,work,checker,f,x):
    target=r["target"]
    cnf=work/"check.cnf"
    assert f.save(cnf)==r["base_cnf"] and len(x)==r["optional_vertices"]
    for cyc in r["cycles"]:
        f.clauses.append(closure.cube.cycle_clause(cyc,set(p),x))
    assert f.save(cnf)==r["cnf_sha256"]
    if r["status"]=="open":
        return
    if r["status"]=="witness":
        q=r["path"]; path_valid(q)
        assert set(p)<=set(q) and (not stopped or p[-1] in (q[0],q[-1]))
        assert len(q)-1==r["length"]>=target
        if mode.startswith("face") or mode in ("repair","group"):
            assert r["length"]==target
        return
    assert r["status"]=="excluded"
    archive=work/"proof.lrat.gz"
    with ZipFile(HERE/r["volume"]) as z,z.open(r["proof"]) as fin,archive.open("wb") as fout:
        shutil.copyfileobj(fin,fout)
    h=sha256()
    with gzip.open(archive,"rb") as raw:
        for block in iter(lambda:raw.read(1024*1024),b""):
            h.update(block)
    assert h.hexdigest()==r["raw_sha256"]
    verdict=closure.cube.rebuild.masks.p.check_proof(cnf,archive,checker)
    assert verdict==r["replay"] and verdict.startswith("VERIFIED UNSAT")


def group_halves(cases,keys):
    counts=Counter(v for k in keys for v in set(cases[k]["path"]))
    pivot=min((v for v,n in counts.items() if n<len(keys)),
              key=lambda v:(abs(len(keys)-2*counts[v]),v))
    left=sorted(k for k in keys if pivot in cases[k]["path"])
    right=sorted(set(keys)-set(left))
    assert left and right and not set(left)&set(right) and set(left+right)==set(keys)
    return [left,right]


def check_groups(file,cat,work,checker,individual_done):
    cases=cat["classes"]
    oriented_keys={k:set() for k in cat["pairs"]}
    for k,c in cases.items():
        for occurrence in c["occurrences"]:
            oriented_keys[occurrence["pair"]].add(k)
    rows=latest(file)
    excluded=set(); witnesses=set(); status=Counter()
    def shape_region(k):
        p=cases[k]["path"]
        a,_=outside(p,False)
        return a
    # Some orientations have many leaf groups. Cache only their already proven domains.
    region=lru_cache(maxsize=512)(shape_region)
    for name,r in rows.items():
        orientation,*branch=name.split(".")
        expected=sorted(oriented_keys[orientation])
        prefix=orientation
        for direction in branch:
            assert direction in {"0","1"} and prefix in rows and rows[prefix]["keys"]==expected
            expected=group_halves(cases,expected)[int(direction)]
            prefix+="."+direction
        assert expected and r["keys"]==expected
        assert r["dimension"]==9 and r["target"]==192
        pins=set.intersection(*(set(cases[k]["path"]) for k in expected))
        possible=set().union(*(region(k) for k in expected))
        assert r["blocks"]==[[0,len(pins)-1]]
        _,faces=check_faces(sorted(pins),possible)
        f,x=face192.formula(sorted(pins),possible,faces)
        selectors=[f.variable() for k in expected]
        f.clauses.append(selectors)
        f.at_most(selectors,1)
        for k,s in zip(expected,selectors):
            f.clauses.extend([-s,x[v]] for v in sorted(set(cases[k]["path"])-pins))
            f.clauses.extend([-s,-x[v]] for v in sorted(possible-region(k)))
        verify_decision(r,sorted(pins),False,"group",work,checker,f,x)
        status[r["status"]]+=1
        if r["status"]=="excluded":
            excluded.update(expected)
        elif r["status"]=="witness":
            covering={k for k in expected if set(cases[k]["path"])<=set(r["path"])}
            assert covering
            witnesses.update(covering)
    individual=set()
    for filename,mode in (("free-tails.jsonl","standard"),("geodesic-face192.jsonl","face192")):
        path=HERE/filename
        if not path.exists():
            continue
        snapshot=read("audit-blocks/"+path.stem+"/ledger.json")
        assert digest_file(path)==snapshot["ledger_sha256"] and snapshot["source_sha256"]==audit_signature()
        for k,r in latest(path).items():
            if r["status"] in {"excluded","capacity"}:
                assert r["target"]==192
                if (filename,k) not in individual_done:
                    replay(r,cases[k]["path"],False,mode,work,checker)
                individual.add(k)
            elif r["status"]=="witness":
                witnesses.add(k)
    covered=excluded|individual
    assert not witnesses&covered
    by_pair={name:dict(total=len(ks),excluded=len(covered&ks),remaining=len(ks-covered),
                       group_excluded=len(excluded&ks),individual_excluded=len(individual&ks))
             for name,ks in oriented_keys.items()}
    return dict(decisions=dict(status),group_excluded=len(excluded),individual_excluded=len(individual),
                overlap=len(excluded&individual),unique_exclusions=len(covered),remaining=len(cases)-len(covered),
                by_orientation=by_pair)


def digest_file(path):
    with path.open("rb") as inp:
        return sha256_stream(inp)


def sha256_stream(inp):
    h=sha256()
    for block in iter(lambda:inp.read(1024*1024),b""):
        h.update(block)
    return h.hexdigest()


def encode_hash(obj):
    return sha256(json.dumps(obj,sort_keys=True,separators=(",",":")).encode("utf8")).hexdigest()


def atomic_record(path,record):
    tmp=path.with_suffix(".pending")
    tmp.write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
    tmp.replace(path)


@lru_cache(maxsize=1)
def audit_signature():
    root=HERE.parent.parent
    paths={Path(__file__).resolve(),Path(closure.cube.rebuild.masks.p.joins.CHECKER).resolve()}
    todo=[face192,face_partition,repair,closure]+[sys.modules[n] for n in ("tail_partition","branch","bridge")]
    visited=set()
    for module in todo:
        if id(module) in visited:
            continue
        visited.add(id(module))
        filename=getattr(module,"__file__",None)
        if not filename:
            continue
        src=Path(filename).resolve()
        if src.suffix!=".py" or not src.is_relative_to(root):
            continue
        paths.add(src)
        todo.extend(child for child in vars(module).values() if isinstance(child,ModuleType))
    sources={p.relative_to(root).as_posix():digest_file(p) for p in sorted(paths)}
    return encode_hash(dict(sources=sources,python=sys.version,
                            compiler=digest_file(Path(closure.cube.rebuild.masks.p.joins.COMPILER))))


def geodesic_blocks(file,cases,mode,work,checker,new_budget):
    """Commit each verified canonical block before proceeding to the next."""
    folder=HERE/"audit-blocks"/file.stem
    folder.mkdir(exist_ok=True,parents=True)
    ledger_bytes=file.read_bytes()
    ledger_hash=sha256(ledger_bytes).hexdigest()
    rows={r["id"]:r for r in map(json.loads,ledger_bytes.splitlines())}
    assert rows.keys()<=cases.keys()
    keys=sorted(rows)
    batch_size=24
    sig=audit_signature()
    digests=[]
    archives={}
    try:
        for start in range(0,len(keys),batch_size):
            batch=keys[start:start+batch_size]
            h=sha256()
            for k in batch:
                r=rows[k]
                assert r["target"]==192
                # Include the actual proof-member bytes. Appending a different
                # member to the same ZIP leaves this receipt valid.
                member=None
                if r["status"]=="excluded":
                    name=r["volume"]
                    if name not in archives:
                        archives[name]=ZipFile(HERE/name)
                    with archives[name].open(r["proof"]) as z:
                        member=sha256_stream(z)
                item=encode_hash([k,cases[k]["path"],r,member])
                h.update(bytes.fromhex(item))
            digest=h.hexdigest()
            digests.append(digest)
            receipt=folder/f"block-{start//batch_size:04d}.json"
            record=dict(source_sha256=sig,evidence_sha256=digest,offset=start,count=len(batch),
                        first=batch[0],last=batch[-1],
                        statuses=dict(Counter(rows[k]["status"] for k in batch)))
            if receipt.exists() and json.loads(receipt.read_bytes())==record:
                continue
            if new_budget is not None:
                if new_budget[0]==0:
                    print(file.name,"paused audit at canonical offset",start,flush=True)
                    return None
                new_budget[0]-=1
            for k in batch:
                replay(rows[k],cases[k]["path"],False,mode,work,checker)
            atomic_record(receipt,record)
            print(file.name,"verified",start,start+len(batch),flush=True)
    finally:
        for archive in archives.values():
            archive.close()
    assert digest_file(file)==ledger_hash, "Decision ledger changed during replay"
    snapshot=dict(ledger_sha256=ledger_hash,source_sha256=sig,
                  checked_blocks_sha256=encode_hash(digests),cases=len(keys),
                  catalogue_cases=len(cases),complete_catalogue=len(keys)==len(cases),
                  statuses=dict(Counter(r["status"] for r in rows.values())))
    atomic_record(folder/"ledger.json",snapshot)
    return rows

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--only",nargs="+",default=["*"])
    parser.add_argument("--max-new-blocks",type=int)
    args=parser.parse_args()
    new_budget=None if args.max_new_blocks is None else [args.max_new_blocks]
    assert new_budget is None or new_budget[0]>=0
    bank=closure.donors(); cat=read("connectors.json"); cases=cat["classes"]
    donor,a,b=parent(); core=donor[a:b+1]
    switched,_,_=repair.changed_parent()
    result={}
    report=HERE/"audit.json"
    if report.exists():
        result=read(report.name)
    def matches(name): return any(fnmatch(name,p) for p in args.only)
    def save(name,record):
        result[name]=record
        atomic_record(report,result)
        print(name,record,flush=True)
    if matches("connectors.json"):
        save("connectors.json",geometry(cat,bank))
    for file in sorted(HERE.glob("arms*.jsonl")):
        if matches(file.name):
            save(file.name,arms(file,cat,bank))
    prof=HERE/"geodesic-face-bounds.jsonl"
    if prof.exists() and matches(prof.name):
        rows=latest(prof); counts=Counter()
        for k,r in rows.items():
            p=cases[k]["path"]; possible,bound=outside(p,False)
            other,_=check_faces(p,possible)
            assert (bound,other,min(bound,other))==(r["reach_edge_upper"],r["face_edge_upper"],r["edge_upper"])
            counts[r["edge_upper"]]+=1
        save(prof.name,dict(cases=len(rows),histogram=dict(sorted(counts.items()))))
    globs=["free-tails.jsonl","repair.jsonl","prefix*-at*.jsonl","tail-depth*.jsonl","face-depth*.jsonl","geodesic-face192.jsonl"]
    files=[f for glob in globs for f in sorted(HERE.glob(glob)) if matches(f.name)]
    grouped=HERE/"groups.jsonl"
    want_groups=grouped.exists() and matches(grouped.name)
    if not files and not want_groups:
        return
    with TemporaryDirectory() as tmp:
        work=Path(tmp); checker=closure.cube.rebuild.masks.compilers(work)[0]
        individual_done=set()
        individual_names={"free-tails.jsonl":"standard","geodesic-face192.jsonl":"face192"}
        for name,mode in individual_names.items():
            file=HERE/name
            if not file.exists() or not (want_groups or matches(name)):
                continue
            # The snapshot manifest is written only after every extant decision
            # has passed. Withdraw an older summary while we check the current evidence.
            for pending in (name,"groups.jsonl"):
                result.pop(pending,None)
            atomic_record(report,result)
            manifest=HERE/"audit-blocks"/file.stem/"ledger.json"
            manifest.unlink(missing_ok=True)
            checked=geodesic_blocks(file,cases,mode,work,checker,new_budget)
            if checked is None:
                return
            individual_done.update((name,k) for k in checked)
            if name!="geodesic-face192.jsonl" or checked.keys()==cases.keys():
                save(name,dict(Counter(r["status"] for r in checked.values())))
        for file in files:
            if file.name in individual_names:
                continue
            rows=latest(file); counts=Counter(); mode="standard"
            prefix=re.fullmatch(r"prefix(\d+)-at(\d+)\.jsonl",file.name)
            if prefix:
                catalogue=prefix_data(int(prefix[1]),cat,bank)
            for k,r in rows.items():
                stopped=False; target=r["target"]
                if prefix:
                    p=catalogue[k]["path"]; assert target==int(prefix[2])
                elif file.name=="repair.jsonl":
                    lo,hi=r["interval"]; p=switched[lo:hi+1]
                    assert k==f"{lo}-{hi}-{target}"
                    mode="repair"
                elif "depth" in file.name:
                    ext=r["extension"]; stopped=r["stopped"]; p=core+ext
                    depth=int(re.search(r"depth(\d+)",file.name)[1])
                    assert len(ext)<=depth and stopped==(len(ext)<depth)
                    assert k==("stop-" if stopped else "free-")+"-".join(map(str,ext)) and target==191
                    path_valid(p)
                    mode="face191" if file.name.startswith("face") else "standard"
                else:
                    p=cases[k]["path"]; assert target==192
                    mode="face192" if file.name.startswith("geodesic") else "standard"
                replay(r,p,stopped,mode,work,checker)
                individual_done.add((file.name,k))
                counts[r["status"]]+=1
            save(file.name,dict(counts))
        if want_groups:
            save(grouped.name,check_groups(grouped,cat,work,checker,individual_done))

if __name__=="__main__":
    main()
