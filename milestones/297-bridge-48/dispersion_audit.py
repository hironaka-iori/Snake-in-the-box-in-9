"""Verify the complete covering argument from its three kinds of evidence."""
from collections import Counter
from hashlib import sha256
from itertools import combinations,product
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def read(name):
    return json.loads((HERE/name).read_bytes())


def digest(name):
    h=sha256()
    with (HERE/name).open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""):h.update(b)
    return h.hexdigest()


def main():
    native=read("patch-audit-archive-c2.json")
    assert native["expected"]==native["observed"]==18864 and native["missing"]==0
    assert native["ledger_prefix_sha256"]==digest("patches-archive-c2.jsonl")
    direct={}
    with (HERE/"patches-archive-c2.jsonl").open("rb") as stream:
        for r in map(json.loads,stream):
            assert r["target"]==192
            if r["status"]=="excluded":direct[r["id"]]="native"
    assert len(direct)==native["status"]["excluded"]
    sat=read("patch-sat-archive-c2-audit.json")
    with (HERE/"patch-sat-archive-c2.jsonl").open("rb") as stream:
        for r in map(json.loads,stream):
            if r["status"]!="excluded":continue
            assert sat["cases"][r["id"]]=="excluded" and r["target"]==192
            direct.setdefault(r["id"],"sat")
    maps=read("interfaces-archive-c2-audit.json")
    assert maps["all_declared_maps_verified"] and maps["catalogue_sha256"]==digest("interfaces-archive-c2.json")
    interfaces={}
    for name,axes,side,cls,fixed,*_ in read("interfaces-archive-c2.json")["instances"]:
        k=f"{name}-{axes[0]}_{axes[1]}-{side}-192"
        assert k not in interfaces
        interfaces[k]=(cls,fixed)
    expected={f"191-{i}-{a}_{b}-{side}-192" for i,(a,b),side in
              product(range(131),combinations(range(9),2),range(4))}
    result=read("coverage.json")
    coverage=result["certificates"]
    assert set(coverage)==expected==set(interfaces)
    counts=Counter()
    for key,(kind,ref) in coverage.items():
        assert ref in direct
        if kind in ("native","sat"):assert key==ref and direct[key]==kind
        else:
            assert kind=="boundary"
            cls,fixed=interfaces[key]
            src,outside=interfaces[ref]
            assert cls==src and fixed<=outside
        counts[kind]+=1
    record=dict(target_at_least=192,archived_snakes=131,faces_per_donor=144,
                labelled_faces=len(expected),minimum_number_of_varying_coordinates=8,
                direct_and_transferred=dict(counts),native_tree_nodes=native["enumerated_tree_nodes"],
                input_sha256={k:digest(k) for k in ["patch-audit-archive-c2.json","patch-sat-archive-c2-audit.json",
                 "patch-sat-archive-c2.jsonl","interfaces-archive-c2-audit.json","coverage.json"]})
    (HERE/"dispersion-audit.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
    print(record,flush=True)


if __name__=="__main__":main()
