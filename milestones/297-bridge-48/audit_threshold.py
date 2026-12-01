"""Rebuild the threshold CNFs, replay the LRAT proofs and verify endpoint covers."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PREV = HERE.parent / "296-escaping-inherited-prefixes"
sys.path.insert(0, str(PREV))
from prefix_branch_audit import children, local, prior
from switch_case_audit import NEAR, optional_cap
from switch_cases import partition

REVISION = "b1b38bcc49fe1ff0a8e30e193847b3b8ed1028c2"


def published(name):
    path = PREV / name
    root = HERE.parent.parent
    relative = path.relative_to(root).as_posix()
    expected = subprocess.check_output(["git", "rev-parse", f"{REVISION}:{relative}"], cwd=root)
    observed = subprocess.check_output(["git", "hash-object", "--path", relative, str(path)], cwd=root)
    assert expected.strip() == observed.strip(), name
    return path.read_bytes()


def constraints():
    cores, items = local.load_prefixes()
    core = cores[48]
    prior.path_valid(core)
    prefix = published("prefix-191.jsonl")
    receipt = json.loads(published("switch-certificate-audit.json"))
    assert sha256(prefix).hexdigest() == receipt["prefix_ledger_sha256"]
    records = [json.loads(line) for line in prefix.splitlines()]
    certified = {r["id"] for r in records if r["status"] == "excluded"}
    inherited = local.inherited_masks(items, 48, certified)
    patterns = json.loads(published("pattern-audit.json"))
    masks = {}
    for target in (191, 192):
        name = f"patterns{target}.json"
        data = published(name)
        assert sha256(data).hexdigest() == patterns[name]["sha256"]
        entries = json.loads(data)["bridges"]["48"]["minimal"]
        masks[target] = inherited | {frozenset(v["left"] + v["right"]) for v in entries}
    return core, masks


@lru_cache(maxsize=64)
def geometry(path, stops):
    orient = path[::-1] if stops[0] else path
    possible, reach = prior.outside(orient, any(stops))
    pins = set(path)
    total, faces = partition(possible, pins)
    covered = set()
    for vs, bits, fixed, cap in faces:
        assert len(vs) == len(set(vs)) == 16 and not covered.intersection(vs)
        covered.update(vs)
        assert all(((u ^ v).bit_count() == 1) == ((i ^ j).bit_count() == 1)
                   for i, u in enumerate(vs) for j, v in enumerate(vs))
        assert bits == sum(1 << i for i, v in enumerate(vs) if v in possible)
        assert fixed == sum(1 << i for i, v in enumerate(vs) if v in pins)
        assert cap == optional_cap(bits, fixed)
    assert covered == set(range(512)) and total == sum(cap for _, _, _, cap in faces)
    return possible, faces, min(reach, len(path)-1+total)


def cycle_is_forbidden(cycle, possible):
    vertices = set(cycle)
    assert len(vertices) == len(cycle) and len(vertices) >= 4 and vertices <= possible
    # A finite graph of minimum degree two contains a cycle.
    assert all(len(NEAR[v] & vertices) >= 2 for v in vertices)


def rebuild(path, target, possible, faces, masks):
    pins = set(path)
    with patch.object(prior.closure.degree_model, "possibilities", return_value=possible):
        formula, x = prior.closure.degree_model.formula(path, pins, 9, target)
    for cycle in prior.face_partition.small_cycles(9, possible):
        cycle_is_forbidden(cycle, possible)
        formula.clauses.append(prior.closure.cube.cycle_clause(cycle, pins, x))
    if target >= 191:
        cuts = local.cuts_for(masks[min(192, target)], pins, possible, x)
        formula.clauses.extend(map(list, cuts))
    deficit = []
    for vs, bits, fixed, cap in faces:
        indices = [i for i in range(16) if (bits & ~fixed) >> i & 1]
        values = [x[vs[i]] for i in indices]
        if not values:
            continue
        counts = prior.closure.cube.thresholds(formula, values, cap+1)
        if cap < len(values):
            formula.clauses.append([-counts[cap]])
            for i, literal in zip(indices, values):
                cap_without = optional_cap(bits ^ (1 << i), fixed)
                if cap_without < cap:
                    formula.clauses.append([-counts[cap_without], literal])
        deficit.extend(-v for v in counts[:cap])
    formula.at_most(deficit, len(deficit) - (target+1-len(pins)))
    return formula, x


def verify_row(row, path, stops, masks, work, checker):
    target = row["target"]
    assert row["dimension"] == 9 and row["bridge"] == 48
    assert row["blocks"] == [[0, len(path)-1]] and list(stops) == row["stops"]
    prior.path_valid(path)
    if all(stops):
        assert row["status"] == "capacity" and row["edge_upper"] == len(path)-1 < target
        return
    possible, faces, upper = geometry(tuple(path), stops)
    assert row["edge_upper"] == upper
    if row["status"] == "capacity":
        assert upper < target
        return
    f, x = rebuild(path, target, possible, faces, masks)
    for cycle in row["cycles"]:
        cycle_is_forbidden(cycle, possible)
    with patch.object(prior, "HERE", HERE):
        prior.verify_decision(row, path, False, "at-least", work, checker, f, x)
    if row["status"] == "witness":
        q = row["path"]
        assert any(q[i:i+len(path)] in (path, path[::-1]) for i in range(len(q)-len(path)+1))
        assert all(not stopped or tip in (q[0], q[-1]) for stopped, tip in zip(stops, (path[0], path[-1])))
        if target >= 191:
            assert not any(m <= set(q) for m in masks[min(192, target)])


def main():
    core, masks = constraints()
    raw = (HERE / "decisions.jsonl").read_bytes()
    attempts = [json.loads(line) for line in raw.splitlines()]
    rows = {}
    tree = {(): (core, (False, False))}
    for row in attempts:
        trace = tuple(row["trace"])
        key = (row["target"], trace)
        assert row["id"] == "/".join((str(key[0]), *trace))
        assert rows.get(key, {}).get("status", "open") == "open"
        rows[key] = row
        for n, step in enumerate(trace, 1):
            if trace[:n] in tree:
                continue
            options = {label: (p, flags) for label, p, flags in children(*tree[trace[:n-1]])}
            tree[trace[:n]] = options[step]
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        checker = prior.closure.cube.rebuild.masks.compilers(work)[0]
        for (target, trace), row in rows.items():
            verify_row(row, *tree[trace], masks, work, checker)
            print(row["id"], row["status"], flush=True)

    targets = sorted({t for t, _ in rows})
    expanded = {trace[:-1] for trace in tree if trace}
    def unresolved(target, trace):
        if any(t <= target and r["status"] in ("capacity", "excluded")
               for (t, tr), r in rows.items() if tr == trace):
            return []
        if trace not in expanded:
            return ["/".join(trace) or "root"]
        frontier = []
        for label, _, _ in children(*tree[trace]):
            frontier.extend(unresolved(target, trace+(label,)))
        return frontier

    covers = {}
    for target in targets:
        remaining = unresolved(target, ())
        covers[target] = dict(excluded=not remaining, unresolved_frontier=remaining)
        if not remaining:
            assert all(r["length"] < target for r in rows.values() if r["status"] == "witness")
    closed = [t for t, v in covers.items() if v["excluded"]]
    result = dict(round296_revision=REVISION, ledger_sha256=sha256(raw).hexdigest(),
                  attempts=len(attempts), distinct_decisions=len(rows),
                  statuses=Counter(r["status"] for r in rows.values()), covers=covers,
                  traced_upper_bound=min(closed)-1 if closed else None)
    prior.atomic_record(HERE / "threshold-audit.json", result)
    print("Certified upper bound", result["traced_upper_bound"])


if __name__ == "__main__":
    main()
