"""Reconstruct the final eight CNFs, verify evidence digests and check the movement graph."""
from tempfile import TemporaryDirectory
from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
import gzip
import json
import iterate

def main():
    h = iterate.HERE
    bank = iterate.closure.donors()
    old = iterate.rows(next((iterate.PREV / "closure").glob("*.jsonl")))
    graph = json.loads((h / "graph.json").read_bytes())
    assert set(old) == {r["id"] for name,(d,p) in bank.items() if name.startswith("191-")
                        for r in iterate.closure.cases(name,d,p,8,48,16)}
    assert len(old)==1179 and all(s in targets for s,targets in graph["directed_neighbours"].items())
    receipts = []
    with TemporaryDirectory() as tmp:
        cnf = Path(tmp)/"case.cnf"
        for key,r in iterate.rows(h/"remaining.jsonl").items():
            seed = old[key]
            assert r["blocks"] == seed["blocks"] and r["seed"]==seed["seed"] and r["target"]==191
            dim,path = bank[r["seed"]]
            mandatory = {v for run in iterate.pins(r,bank) for v in run}
            f,x = iterate.closure.degree_model.formula(path,mandatory,dim,191)
            images = iterate.closure.compatible(dict(r,path=path))
            assert list(images.values()) == r["maps"] == seed["maps"]
            for vertices in sorted(images,key=lambda vs:tuple(sorted(vs))):
                f.clauses.append([-x[v] for v in sorted(vertices-mandatory)])
            assert f.save(cnf)==r["base_cnf"]==seed["base_cnf"]
            for cycle in r["cycles"]:
                f.clauses.append(iterate.closure.cube.cycle_clause(cycle,mandatory,x))
            assert f.save(cnf)==r["cnf_sha256"]
            if r["status"]=="excluded":
                with ZipFile(h/r["volume"]) as z, z.open(r["proof"]) as entry, gzip.open(entry) as data:
                    digest=sha256()
                    while block:=data.read(1024*1024):
                        digest.update(block)
                assert digest.hexdigest()==r["raw_sha256"] and r["replay"].startswith("VERIFIED UNSAT")
                receipts.append(key)
    print("verified final proof identities",sorted(receipts))
    print("remaining",graph["open_or_witness"])

if __name__=="__main__":
    main()
