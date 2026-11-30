"""Check the independent archive enumerations and package the verified totals."""
from collections import Counter
from hashlib import sha256
from math import comb
from tempfile import TemporaryDirectory
from pathlib import Path
from zipfile import ZipFile
from importlib.util import module_from_spec, spec_from_file_location
import gzip
import json
from search import HERE, inputs, check_row
spec=spec_from_file_location("archive_vertex_certificates",HERE/"certify.py")
model=module_from_spec(spec)
spec.loader.exec_module(model)


def main():
    bank={tag:p for tag,dim,p in inputs() if tag.startswith("191-")}
    assert len(bank)==131
    native=sha256((HERE/"Overlap.cs").read_bytes()).hexdigest()
    counts=Counter()
    largest=0
    cycles=0
    proofs=0
    proof_names={}
    with TemporaryDirectory() as temp:
        cnf=Path(temp)/"reconstructed.cnf"
        for i in range(131):
            tag=f"191-{i}"
            path=bank[tag]
            r=json.loads((HERE/"k3"/(tag+".json")).read_bytes())
            assert r["native_sha256"]==native
            check_row(path,3,r)
            for c in r["cases"]:
                assert "path" not in c
                largest=max(largest,c["largest_reachable_candidate_count"])
                counts.update({k:v for k,v in c.items() if k!="largest_reachable_candidate_count"})
            dest=HERE/"certificates"
            s=json.loads((dest/(tag+".json")).read_bytes())
            assert s["donor"]==tag and s["status"]=="excluded" and s["replay"].startswith("VERIFIED UNSAT")
            f,x=model.formula(path,set(),3,192)
            model.local_clauses(f,x,path,3)
            assert f.save(cnf)==s["base_sha256"]
            for c in s["cycles"]:
                f.clauses.append(model.cycle_clause(c,set(),x))
            assert f.save(cnf)==s["cnf_sha256"]
            packname=dest/f"proofs-{i//12:02d}.zip"
            proof_names.setdefault(packname,set()).add(s["proof"])
            with ZipFile(packname) as pack:
                assert sha256(gzip.decompress(pack.read(s["proof"]))).hexdigest()==s["raw_sha256"]
            cycles+=len(s["cycles"]);proofs+=1
    for name,members in proof_names.items():
        with ZipFile(name) as pack:
            assert set(pack.namelist())==members
    assert counts["deletions"]==131*sum(comb(192,i) for i in range(4))
    result=dict(donors=len(bank),loss_limit=3,counts=counts,largest_reachable_candidate_count=largest,
                independently_replayed_exclusions=proofs,cycle_cuts=cycles)
    (HERE/"summary.json").write_text(json.dumps(result,indent=2)+"\n",encoding="ascii")
    print(result)


if __name__=="__main__":
    main()
