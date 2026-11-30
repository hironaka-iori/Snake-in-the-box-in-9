"""Search all deletions of up to k old vertices and arbitrary outside additions in a donor interval."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.parent.parent.glob("287-*"))))
from corners import CSC, inputs, verify

FIELDS = ("deletions", "enough_single_candidates", "passes_endpoint_bound", "old_runs_reachable",
          "enough_reachable_candidates", "largest_reachable_candidate_count", "subset_search_nodes")


def independent_inventory(path, cap):
    index = {v: i for i, v in enumerate(path)}
    totals = [0] * 4
    rows = {}
    offsets = [sum(comb(192, j) for j in range(k)) for k in range(cap+1)]
    for v in range(512):
        if v in index:
            continue
        contacts = {index[w] for b in range(9) if (w := v ^ (1 << b)) in index}
        candidates = set()
        for retained_count in range(min(2, len(contacts))+1):
            if len(contacts) - retained_count > cap:
                continue
            for keep in combinations(sorted(contacts), retained_count):
                dropped = contacts.difference(keep)
                obligations = [{i-1, i+1} for i in keep if 0 < i < 191 and dropped.isdisjoint([i-1, i+1])]
                for extras in product(*obligations):
                    omitted = frozenset(dropped.union(extras))
                    if len(omitted) <= cap and omitted.isdisjoint(keep):
                        candidates.add(omitted)
        minimal = [s for s in candidates if not any(t < s for t in candidates)]
        ranks = []
        for s in minimal:
            totals[len(s)] += 1
            ranks.append(offsets[len(s)] + sum(comb(v, j) for j, v in enumerate(sorted(s), 1)))
        rows[v] = sorted(ranks)
    return rows, totals


def stable_digest(data):
    return sha256(json.dumps(data, separators=(",", ":"), sort_keys=True).encode("ascii")).hexdigest()


def check_row(path, cap, row):
    inventory, totals = independent_inventory(path, cap)
    assert stable_digest(inventory) == row["inventory_sha256"] and totals == row["templates_by_size"]
    assert stable_digest(path) == row["seed_sha256"]
    for d, case in enumerate(row["cases"]):
        if case.get("path"):
            witness = case["path"]
            verify(witness)
            assert len(witness) >= 193 and len(set(path)-set(witness)) == d
        else:
            assert case["deletions"] == comb(192, d)
    assert len(row["cases"]) == cap+1 or row["cases"][-1].get("path")


def solve(exe, scratch, tag, path, cap):
    source = scratch / "donor.tsv"
    result, table = scratch / "counts.tsv", scratch / "templates.tsv"
    result.unlink(missing_ok=True)
    table.unlink(missing_ok=True)
    source.write_text(tag + "\t" + ",".join(map(str, path)) + "\n", encoding="ascii")
    subprocess.run([str(exe), str(cap), str(source), str(result), str(table)], check=True)
    native_table = {}
    for line in table.read_text().splitlines():
        donor, vertex, ranks = line.split("\t")
        assert donor == tag
        native_table[int(vertex)] = [int(v) for v in ranks.split(",") if v]
    cases = []
    for line in result.read_text().splitlines():
        name, loss, counts, raw_totals, witness = line.split("\t")
        assert name == tag and int(loss) == len(cases)
        case = dict(zip(FIELDS, map(int, counts.split(",")), strict=True))
        if witness:
            case["path"] = list(map(int, witness.split(",")))
        cases.append(case)
    row = dict(donor=tag, loss_limit=cap, seed_sha256=stable_digest(path),
               inventory_sha256=stable_digest(native_table), templates_by_size=list(map(int,raw_totals.split(","))),
               native_sha256=sha256((HERE / "Overlap.cs").read_bytes()).hexdigest(), cases=cases)
    check_row(path, cap, row)
    return row


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cap", type=int, choices=range(4))
    parser.add_argument("start", type=int, nargs="?", default=0)
    parser.add_argument("stop", type=int, nargs="?", default=131)
    parser.add_argument("--audit-only", action="store_true")
    args = parser.parse_args()
    if not 0 <= args.start < args.stop <= 131:
        parser.error("Use a nonempty donor interval within 0 to 131, exclusive at its upper end.")
    bank = {name: p for name, dim, p in inputs() if name.startswith("191-")}
    assert len(bank) == 131
    dest = HERE / f"k{args.cap}"
    dest.mkdir(exist_ok=True)
    with TemporaryDirectory() as work:
        tmp = Path(work)
        exe = tmp / "Overlap.exe"
        if not args.audit_only:
            subprocess.run([CSC, "/nologo", "/optimize+", "/out:"+str(exe), str(HERE/"Overlap.cs")], check=True)
        for i in range(args.start, args.stop):
            tag = f"191-{i}"
            path = bank[tag]
            verify(path)
            assert len(path) == 192
            f = dest / (tag+".json")
            if f.exists() or args.audit_only:
                row = json.loads(f.read_bytes())
                check_row(path, args.cap, row)
            else:
                row = solve(exe, tmp, tag, path, args.cap)
                staging = f.with_suffix(".tmp")
                staging.write_text(json.dumps(row, separators=(",", ":"))+"\n", encoding="ascii")
                staging.replace(f)
            case = row["cases"][-1]
            print(tag, case["deletions"], case["enough_reachable_candidates"], case["subset_search_nodes"],
                  "witness" if "path" in case else "excluded", flush=True)
            if "path" in case:
                break
