"""Collect the two parity decisions for every representative and check the archived evidence."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import gzip
import json
from anchors import HERE, fixed, project, save, verify


def summarise():
    groups = json.loads((HERE / "projections.json").read_bytes())
    rows = [json.loads(line) for line in (HERE / "archive-results.jsonl").read_bytes().splitlines()]
    keyed = {(r["key"], r["offset"]): r for r in rows}
    assert len(rows) == len(keyed) == 2 * len(groups)
    totals = {8: Counter(), 9: Counter()}
    examples = {}
    proofs = {}
    for key, group in groups.items():
        dim, axis, q = group["dimension"], group["axis"], group["q"]
        count = totals[dim]
        count["labelled_cases"] += len(group["occurrences"])
        count["shapes"] += 1
        rigid = 0
        for off in (0, 1):
            row = keyed[key, off]
            different = row["different"]
            assert different["target"] == len(q) - 1
            rigid += different["status"] == "excluded"
            count["change_" + different["status"]] += 1
            for stage in ("different", "longer"):
                if stage not in row:
                    assert different["status"] == "excluded"
                    continue
                decision = row[stage]
                if stage == "longer":
                    assert decision["target"] == (192 if dim == 9 else 99)
                    count["threshold_" + decision["status"]] += 1
                if decision["status"] == "excluded":
                    assert decision["replay"].startswith("VERIFIED UNSAT")
                    proofs[decision["proof"]] = decision["raw_sha256"]
                if decision["status"] == "witness":
                    path = decision["path"]
                    verify(path)
                    v = project(path, axis)
                    assert max(path) < 1 << dim and len(v) == len(q) and v != q
                    assert all(v[i] == q[i] for i in fixed(len(q), 2, off))
                    assert len(path) - 1 == decision["length"] >= decision["target"]
                    if dim not in examples or decision["length"] > examples[dim]["length"]:
                        examples[dim] = dict(key=key, offset=off, length=decision["length"],
                                             donor_axis=group["occurrences"][0], changed=decision["changed"])
        count[f"shapes_with_{rigid}_rigid_parities"] += 1
    with ZipFile(HERE / "archive-proofs.zip") as pack:
        assert set(pack.namelist()) == set(proofs)
        for name, digest in proofs.items():
            assert sha256(gzip.decompress(pack.read(name))).hexdigest() == digest
    result = dict(dimensions=totals, distinct_proofs=len(proofs), longest_saved_changed_examples=examples)
    save(HERE / "summary.json", result)
    print(json.dumps(result))


if __name__ == "__main__":
    summarise()
