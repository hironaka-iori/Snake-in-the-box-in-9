"""Reconstruct case coverage and verify the stored constructive and exclusion evidence."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import gzip
import json
from blocks import HERE, cases, cube, donors
from importlib.util import module_from_spec,spec_from_file_location
spec=spec_from_file_location("free_block_closure",HERE/"closure.py")
closure=module_from_spec(spec);spec.loader.exec_module(closure)
compatible=closure.compatible
formula=closure.degree_model.formula
from corners import shape


def verify_proof(pack,row):
    assert row["replay"].startswith("VERIFIED UNSAT")
    digest=sha256()
    with pack.open(row["proof"]) as member,gzip.open(member,"rb") as raw:
        while block:=raw.read(1024*1024):
            digest.update(block)
    assert digest.hexdigest()==row["raw_sha256"]


def main():
    bank=donors()
    files=sorted((HERE/"compact").glob("*.jsonl"))+sorted((HERE/"closure").glob("*.jsonl"))
    summary={}; graph=defaultdict(set); closure_ids=set(); archive_hits=[]
    checked={}
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/"case.cnf"
        for file in files:
            latest={r["id"]:r for r in map(json.loads,file.read_bytes().splitlines())}
            counts=Counter();sources=defaultdict(Counter);witness_shapes=set();distinct=defaultdict(set)
            for key,r in latest.items():
                dim,path=bank[r["seed"]]
                assert dim==r["dimension"]
                required={path[i] for lo,hi in r["blocks"] for i in range(lo,hi+1)}
                f,x=formula(path,required,dim,r["target"])
                if "maps" in r:
                    images=compatible(dict(r,path=path))
                    assert list(images.values())==r["maps"]
                    for vs in sorted(images,key=lambda a:tuple(sorted(a))):
                        f.clauses.append([-x[v] for v in sorted(vs-required)])
                    distinct[r["seed"]].update(images.keys())
                    if r["seed"].startswith("191-"):
                        graph[r["seed"]].update(v[0] for v in r["maps"])
                        closure_ids.add(key)
                assert f.save(cnf)==r["base_cnf"]
                for c in r["cycles"]:
                    f.clauses.append(cube.cycle_clause(c,required,x))
                assert f.save(cnf)==r["cnf_sha256"]
                if r["status"]=="excluded":
                    archive=file.parent/r.get("volume",file.with_suffix(".zip").name)
                    if archive not in checked:
                        checked[archive]=ZipFile(archive)
                    verify_proof(checked[archive],r)
                elif r["status"]=="witness":
                    p=r["path"];cube.verify(p)
                    assert max(p)<1<<dim and required<=set(p) and len(p)-1==r["length"]>=r["target"]
                    witness_shapes.add(shape(p))
                    if dim==9: archive_hits.append(key)
                counts[r["status"]]+=1
                sources[r["seed"]][r["status"]]+=1
            summary[file.stem]=dict(cases=len(latest),counts=counts,sources=sources,distinct_witness_shapes=len(witness_shapes),
                                    distinct_compatible_images={s:len(vs) for s,vs in distinct.items()})
    for z in checked.values():z.close()
    expected={job["id"] for k,(d,p) in bank.items() if k.startswith("191-") for job in cases(k,d,p,8,48,16)}
    closed=closure_ids==expected
    # The closure may be collected in several numbered batches.
    for file in (HERE/"closure").glob("191*.jsonl"):
        latest={r["id"]:r["status"] for r in map(json.loads,file.read_bytes().splitlines())}
        closed=closed and all(s=="excluded" for s in latest.values())
    local=[json.loads(p.read_bytes()) for p in (HERE/"peers/decisions").glob("*-images.json")]
    masks={v["vertices_hex"]:v["donor"] for r in local for v in r["images"]}
    reached={}
    for s in graph:
        used={s};todo=[s]
        while todo:
            other=todo.pop()
            for v in graph.get(other,[]):
                if v not in used:
                    used.add(v);todo.append(v)
        reached[s]=used
    components={tuple(sorted(v for v in reach if s in reached.get(v,set()))) for s,reach in reached.items()}
    classes=Counter(len(c) for c in components)
    result=dict(families=summary,archive_191_closure=closed,classified_archive_windows=len(closure_ids),
                directed_pairs_including_loops=sum(map(len,graph.values())),strong_component_sizes=classes,
                reachable_from_191_9=sorted(reached.get("191-9",[])),
                directed_neighbours={s:sorted(v) for s,v in graph.items()},outside_witness_cases=archive_hits,
                first_witness_compatible_images=len(masks),first_witness_compatible_shapes=len(set(masks.values())))
    (HERE/"summary.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print([(k,v["counts"]) for k,v in summary.items()])
    print("closure",closed,"cases",len(closure_ids))


if __name__=="__main__":
    main()
