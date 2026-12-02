"""Assemble the complete 86-class result and check all published coordinate identifications."""
from collections import Counter
from hashlib import sha256
import json
from math import comb

from extend import HERE, valid


def main():
    bank = json.loads((HERE.parents[2] / "work/bank9.json").read_bytes())
    classes = json.loads((HERE / "classes.json").read_bytes())["classes"]
    donors = [r["vertex_sequence"] for r in bank]
    for path in donors:
        assert len(path) == 192
        valid(path, 9)
    covered = []
    for r in classes:
        for item in r["sources"]:
            i, side = item["donor"], item["side"]
            axes = item["permutation"]
            assert sorted(axes) == list(range(9))
            def transform(v):
                return item["translation"] ^ sum(((v >> k) & 1) << j for k, j in enumerate(axes))
            assert {transform(v) for v in donors[i][side::2]} == set(r["points"])
            covered.append((i, side))
    assert sorted(covered) == [(i, s) for i in range(len(donors)) for s in (0, 1)]
    totals = Counter()
    all_indices = []
    digest = sha256((HERE / "Extensions.cs").read_bytes()).hexdigest()
    for file in sorted(HERE.glob("omissions-3-from-*-stride-1-0.json")):
        data = json.loads(file.read_bytes())
        assert data["witness"] is None and data["source_sha256"] == digest
        for row in data["complete_classes"]:
            assert row["surveyed"] == comb(96, 3) and row["decisions"].get("limited", 0) == 0
            totals.update({k: row[k] for k in ("surveyed", "surviving_starts", "subset_branches")})
            totals.update(row["decisions"])
            all_indices.append(row["index"])
    assert sorted(all_indices) == list(range(len(classes))) and totals["surveyed"] == len(classes) * comb(96, 3)
    result = dict(record_shapes=len(donors), labelled_parity_classes=len(covered), isometry_classes=len(classes),
                  exact_omissions=3, totals=totals, minimum_omissions_per_parity=4,
                  maximum_intersection=184, minimum_new_sites_at_192=9, minimum_symmetric_difference_at_192=17)
    (HERE / "summary.json").write_text(json.dumps(result, indent=2) + "\n", encoding="ascii")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
