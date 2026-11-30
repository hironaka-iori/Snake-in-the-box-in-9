"""Check every gap, certificate digest and explicit lower bound; derive the maxima from these records."""
from collections import Counter
from hashlib import sha256
from zipfile import ZipFile
import gzip
import json
from gap import HERE, focus, fixed, save
from corners import project, verify


def summarise(extra):
    q = focus()
    expected = {(off, k) for off in (0, 1) for k in range(len(fixed(len(q), 2, off)) - 1)}
    results = {pair: [] for pair in expected}
    minimum = len(q) - 1 + extra
    longest = None
    for log, archive in [(f"extra-{extra}-target-192.jsonl", f"extra-{extra}-proofs.zip"),
                         (f"capacity-{extra}.jsonl", f"capacity-{extra}-proofs.zip")]:
        rows = [json.loads(line) for line in (HERE / log).read_bytes().splitlines()]
        digests = {}
        for row in rows:
            off, gap = pair = (row["offset"], row["gap"])
            results[pair].append(row)
            anchors = fixed(len(q), 2, off)
            left, right = anchors[gap:gap + 2]
            assert [row["left"], row["right"]] == [left, right]
            assert row["projected_edges"] == minimum
            if row["status"] == "excluded":
                assert row["replay"].startswith("VERIFIED UNSAT")
                digests[row["proof"]] = row["raw_sha256"]
            if row["status"] == "witness":
                p = row["path"]
                verify(p)
                v = project(p, 0)
                assert min(p) >= 0 and max(p) < 512 and len(v) - 1 == minimum
                assert all(v[i if i <= left else i + extra] == q[i] for i in anchors)
                assert row["length"] == len(p) - 1 >= row["target"]
                if longest is None or row["length"] > longest["length"]:
                    longest = dict(offset=off, gap=gap, length=row["length"], path=p,
                                   left=left, right=right, projected_segment=v[left:right + extra + 1])
        with ZipFile(HERE / archive) as pack:
            assert set(pack.namelist()) == set(digests)
            for name, digest in digests.items():
                assert sha256(gzip.decompress(pack.read(name))).hexdigest() == digest
    counts = Counter()
    best = longest["length"] if longest else None
    for pair, rows in results.items():
        excluded = {r["target"] for r in rows if r["status"] == "excluded"}
        witnessed = {r["target"] for r in rows if r["status"] == "witness"}
        assert 192 in excluded
        if minimum in excluded:
            counts["no_lift"] += 1
        else:
            assert minimum in witnessed
            counts["admits_lift"] += 1
            assert min(excluded) <= best + 1
    return dict(extra_projected_edges=extra, cases=len(results), counts=counts, maximum=best, example=longest)


if __name__ == "__main__":
    result = [summarise(extra) for extra in (2, 4)]
    save(HERE / "summary.json", result)
    for row in result:
        print({k: v for k, v in row.items() if k != "example"})
