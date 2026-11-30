"""Reconstruct every decision formula, check its stored proof digest and summarise the families."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import sys
from detours import HERE, RELEASE, encode, fixed, project, save, verify
sys.path.insert(0,str(HERE/"full-cube"))
import anchor_set


def proof_file(name, row):
    digest = sha256()
    with gzip.open(name,"rb") as raw:
        while block := raw.read(1024*1024):
            digest.update(block)
    assert digest.hexdigest() == row["raw_sha256"]
    assert row["replay"].startswith("VERIFIED UNSAT")


def main():
    data = json.loads((RELEASE/"seeds.json").read_bytes())
    projected, full = [], []
    with TemporaryDirectory() as folder:
        cnf = Path(folder)/"formula.cnf"
        for p in sorted((HERE/"decisions").glob("*.json")):
            r = json.loads(p.read_bytes())
            seed = p.name.split("-")[0]
            f, choices, _, _ = encode(data[seed], r["parity"], set(r["active"]), r["target"], r["min_detours"])
            assert f.save(cnf) == r["cnf_sha256"]
            assert [len(a) for a in choices] == r["route_counts"]
            if r["status"] == "excluded":
                proof_file(HERE/"proofs"/r["proof"],r)
            elif r["status"] == "witness":
                verify(r["path"])
                v = project(r["path"],data[seed]["axis"])
                source = data[seed]["q"]
                ids = fixed(len(source),2,r["parity"])
                positions = [v.index(source[i]) for i in ids]
                assert positions[0]==0 and positions[-1]==len(v)-1
                for j in range(len(ids)-1):
                    assert positions[j+1]-positions[j] == ids[j+1]-ids[j] + 2*(j in r["detours"])
                assert len(r["detours"])>=r["min_detours"] and set(r["detours"])<=set(r["active"])
                assert len(r["path"])-1>=r["target"]
            projected.append(dict(file=p.relative_to(HERE).as_posix(),seed=seed,parity=r["parity"],
                                  gaps=len(choices),route_choices=sum(r["route_counts"]),
                                  target=r["target"],min_detours=r["min_detours"],status=r["status"],length=r.get("length")))
        first_data = data["9"]
        old = first_data["path"]
        first_visit = {}
        for v in old:
            first_visit.setdefault(v & ~(1<<first_data["axis"]),v)
        roots=[HERE/"full-cube",HERE/"full-cube/sparse"]
        for root in roots:
            for p in sorted(root.glob("*.json")):
                r=json.loads(p.read_bytes())
                indices = r["projected_indices"] if "projected_indices" in r else fixed(len(first_data["q"]),2,r["parity"])
                pins={first_visit[first_data["q"][i]] for i in indices}
                assert pins==set(r["anchors"]) and pins<=set(old)
                f,x=anchor_set.formula(old,pins,r["loss"],r["target"])
                assert f.save(cnf)==r["base_cnf_sha256"]
                for c in r["cycles"]:
                    f.clauses.append(anchor_set.cycle_clause(c,pins,x))
                assert f.save(cnf)==r["cnf_sha256"]
                if r["status"]=="excluded":
                    proof_file(root/r["proof"],r)
                elif r["status"]=="witness":
                    verify(r["path"])
                    assert pins<=set(r["path"]) and len(r["path"])-1>=r["target"]
                    assert r["loss"] is None or len(set(old)-set(r["path"]))<=r["loss"]
                full.append(dict(file=p.relative_to(HERE).as_posix(),required_vertices=len(pins),loss=r["loss"],
                                 target=r["target"],status=r["status"],cycles=len(r["cycles"])))
    save(HERE/"summary.json",dict(projected=projected,full_cube=full))
    print(len(projected),"projected cases and",len(full),"full-cube cases")


if __name__ == "__main__":
    main()
