"""Verify the labelled prefix exclusions, decision formulae and saved paths."""
from collections import Counter
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "295-short-connectors"
REVISION = "429cae31444528bd3c6fc209586e623cb4a72f4f"
sys.path.insert(0, str(PREVIOUS))
spec = spec_from_file_location("round295_audit", PREVIOUS / "audit.py")
prior = module_from_spec(spec)
spec.loader.exec_module(prior)


def published(name):
    path = PREVIOUS / name
    relative = path.relative_to(HERE.parent.parent).as_posix()
    expected = subprocess.check_output(
        ["git", "rev-parse", f"{REVISION}:{relative}"], cwd=HERE.parent.parent)
    actual = subprocess.check_output(
        ["git", "hash-object", "--path", relative, str(path)], cwd=HERE.parent.parent)
    assert expected.strip() == actual.strip(), name
    return path


def load_prefixes():
    report = json.loads(published("audit.json").read_bytes())
    cases = json.loads(published("connectors.json").read_bytes())["classes"]
    middles = {}
    for case in cases.values():
        for occurrence in case["occurrences"]:
            if occurrence["pair"] == "88-forward-reverse" and len(occurrence["interior"]) == 1:
                bridge, = occurrence["interior"]
                path = case["path"]
                prior.path_valid(path)
                assert len(path) == 81 and bridge not in middles
                middles[bridge] = path
    assert middles.keys() == {48, 305}
    items = {}
    for size in (8, 16):
        cat = json.loads(published(f"prefix{size}.json").read_bytes())
        ledger = f"prefix{size}-at191.jsonl"
        decisions = prior.latest(published(ledger))
        assert Counter(r["status"] for r in decisions.values()) == report[ledger]
        assert decisions.keys() == cat.keys()
        for key, case in cat.items():
            row = decisions[key]
            assert row["target"] == 191 and key not in items
            representative = case["path"]
            examples = []
            for example in case["examples"]:
                bridge = example["bridge"]
                core = middles[bridge]
                tail = example["tail"]
                assert len(tail) == size and example["side"] in ("left", "right")
                full = tail[::-1] + core if example["side"] == "left" else core + tail
                if not examples:
                    assert full == representative
                prior.path_valid(full)
                assert prior.shape(full) == key
                examples.append((bridge, frozenset(tail)))
            assert examples
            items[key] = (size, row["status"], representative, examples)
    return middles, items


def inherited_masks(items, bridge, newer):
    # A connected induced path contained in an induced path occurs contiguously.
    # A 191+ extension therefore cannot contain core union any of these tails.
    masks = {tail for key, (_, status, _, examples) in items.items()
             if status in {"capacity", "excluded"} or key in newer
             for label, tail in examples if label == bridge}
    return {tail for tail in masks if not any(other < tail for other in masks)}


def labelled_donor(core):
    cases = json.loads((HERE.parent / "294-wider-free-block" / "short-middles.json").read_bytes())
    entry, = (r for r in cases["classes"].values() if len(r["path"]) == 81)
    assert entry["donor"] == "190-153" and sorted(entry["perm"]) == list(range(9))
    dim, source = prior.closure.donors()[entry["donor"]]
    donor = [entry["translation"] ^ sum(1 << entry["perm"][i] for i in range(9) if v & (1 << i))
             for v in source]
    prior.path_valid(donor)
    lo, hi = entry["indices"]
    assert dim == 9 and len(donor) == 191 and donor[lo:hi+1] in (core, core[::-1])
    return set(donor)


def cuts_for(masks, pins, possible, x):
    return sorted({tuple(-x[v] for v in sorted(tail - pins)) for tail in masks if tail <= possible})


@lru_cache(maxsize=1)
def archived_190_shapes():
    bank = [p for name, (dim, p) in prior.closure.donors().items() if name.startswith("190-")]
    assert len(bank) == 1042 and all(len(p) == 191 for p in bank)
    return {prior.shape(path) for path in bank}


def check_witness(path, p, masks):
    assert any(path[i:i+len(p)] in (p, p[::-1]) for i in range(len(path)-len(p)+1))
    vertices = set(path)
    assert all(not mask <= vertices for mask in masks)
    if len(path) == 191 and masks:
        assert prior.shape(path) not in archived_190_shapes()


def check_row(r, p, bridge, masks, work, checker):
    target = r["target"]
    pins = set(p)
    possible, reachable = prior.outside(p, False)
    forest_bound, faces = prior.check_faces(p, possible)
    assert r["bridge"] == bridge and r["dimension"] == 9
    assert r["blocks"] == [[0, len(p)-1]] and r["edge_upper"] == min(reachable, forest_bound)
    if target == 192:
        f, x = prior.face192.formula(p, possible, faces)
    elif target == 191:
        f, x = prior.face_partition.formula(p, possible, faces, target)
    else:
        assert len(p) - 1 <= target < 191
        with patch.object(prior.closure.degree_model, "possibilities", return_value=possible):
            f, x = prior.closure.degree_model.formula(p, pins, 9, target)
        f.at_most(list(x.values()), target+1-len(p))
        for vertices, bits, cap in faces:
            lits = [x[vertex] for i, vertex in enumerate(vertices) if (bits >> i) & 1]
            if len(lits) > cap:
                f.at_most(lits, cap)
    cuts = cuts_for(masks, pins, possible, x)
    assert len(cuts) == r["active_clauses"]
    f.clauses.extend(map(list, cuts))
    with patch.object(prior, "HERE", HERE):
        prior.verify_decision(r, p, False, "face-escape", work, checker, f, x)
    if r["status"] == "witness":
        check_witness(r["path"], p, masks)


def check_overlap(r, p, reference, masks, work, checker):
    pins = set(p)
    possible, _ = prior.outside(p, False)
    missing = reference - possible
    loss = r["loss"]
    assert r["id"] == f"{r['bridge']}-{loss}" and loss >= 0
    assert r["blocks"] == [[0, len(p)-1]] and r["dimension"] == 9
    assert r["unavailable"] == sorted(missing)
    if len(missing) > loss:
        assert r["status"] == "unavailable"
        return
    with patch.object(prior.closure.degree_model, "possibilities", return_value=possible):
        f, x = prior.closure.degree_model.formula(p, pins, 9, r["target"])
    optional = sorted((reference - missing) - pins)
    f.at_most([-x[v] for v in optional], loss - len(missing))
    f.clauses.extend(map(list, cuts_for(masks, pins, possible, x)))
    with patch.object(prior, "HERE", HERE):
        prior.verify_decision(r, p, False, "overlap", work, checker, f, x)
    if r["status"] == "witness":
        check_witness(r["path"], p, masks)
        assert len(reference - set(r["path"])) <= loss


def check_regrowth(file, middles, items, certified):
    bridges = json.loads(file.read_bytes())["bridges"]
    result = {}
    for label, row in bridges.items():
        bridge = int(label)
        core = middles[bridge]
        old_masks = inherited_masks(items, bridge, ())
        all_masks = inherited_masks(items, bridge, certified)
        found = {}
        for name in ("best", "best_escaped"):
            witness = row[name]
            if witness is None:
                found[name] = None
                continue
            path = witness["path"]
            left, right = witness["arm_lengths"]
            prior.path_valid(path)
            assert witness["edges"] == len(path)-1 and left >= 0 and right >= 0
            assert left + len(core) + right == len(path) and path[left:left+len(core)] == core
            vertices = set(path)
            old_conflicts = sum(mask <= vertices for mask in old_masks)
            if name == "best_escaped":
                assert old_conflicts == 0
                check_witness(path, core, old_masks)
            new_conflicts = sum(mask <= vertices for mask in all_masks)
            found[name] = dict(edges=len(path)-1, minimal_round295_masks_contained=old_conflicts,
                               minimal_current_masks_contained=new_conflicts)
            if len(path) == 191:
                found[name]["shape_in_190_archive"] = prior.shape(path) in archived_190_shapes()
        if found["best_escaped"] is not None:
            assert found["best"]["edges"] >= found["best_escaped"]["edges"]
        result[bridge] = found
    return result


def main():
    middles, items = load_prefixes()
    eligible = {k for k, (n, status, _, _) in items.items() if n == 8 and status == "open"}
    certified = set()
    result = {"round295_revision": REVISION, "eligible_eight_vertex_prefixes": len(eligible)}
    files = sorted((f for f in HERE.glob("*.jsonl") if re.fullmatch(r"(prefix|roots)-\d+\.jsonl", f.name)),
                   key=lambda f: (f.name != "prefix-191.jsonl", f.name))
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        checker = prior.closure.cube.rebuild.masks.compilers(work)[0]
        for file in files:
            mode, length = file.stem.split("-")
            attempts = list(map(json.loads, file.read_bytes().splitlines()))
            rows = {}
            for r in attempts:
                key = r["id"]
                assert rows.get(key, {}).get("status", "open") == "open"
                assert r["target"] == int(length)
                snapshot = r["certified_prefixes"]
                assert snapshot == sorted(set(snapshot)) and set(snapshot) <= certified
                if mode == "prefix":
                    assert key in eligible and key not in snapshot
                    _, _, p, examples = items[key]
                    bridge = examples[0][0]
                else:
                    bridge = int(key)
                    p = middles[bridge]
                masks = inherited_masks(items, bridge, snapshot)
                check_row(r, p, bridge, masks, work, checker)
                if file.name == "prefix-191.jsonl" and r["status"] == "excluded":
                    certified.add(key)
                rows[key] = r
            counts = Counter(r["status"] for r in rows.values())
            by_bridge = {b: Counter(r["status"] for r in rows.values() if r["bridge"] == b) for b in middles}
            result[file.name] = dict(checked=len(rows), attempts=len(attempts), statuses=counts, by_bridge=by_bridge)
            print(file.name, dict(counts), flush=True)
        overlap_files = sorted(HERE.glob("donor-loss-*.jsonl"))
        if overlap_files:
            reference = labelled_donor(middles[48])
        for file in overlap_files:
            length = int(file.stem.removeprefix("donor-loss-"))
            assert length in (190, 191, 192)
            rows = prior.latest(file)
            by_bridge = {}
            for r in rows.values():
                assert r["target"] == length
                snapshot = r["certified_prefixes"]
                assert snapshot == sorted(set(snapshot)) and set(snapshot) <= certified
                bridge = r["bridge"]
                masks = inherited_masks(items, bridge, snapshot)
                check_overlap(r, middles[bridge], reference, masks, work, checker)
                by_bridge.setdefault(bridge, {}).setdefault(r["status"], []).append(r["loss"])
            result[file.name] = dict(checked=len(rows), by_bridge=by_bridge)
            print(file.name, by_bridge, flush=True)
    result["eight_vertex_exclusions_including_round295"] = sum(
        n == 8 and (status in {"excluded", "capacity"} or k in certified)
        for k, (n, status, _, _) in items.items())
    result["minimal_labelled_masks"] = {
        bridge: dict(Counter(map(len, inherited_masks(items, bridge, certified))))
        for bridge in sorted(middles)}
    regrowth = HERE / "regrow.json"
    if regrowth.exists():
        result[regrowth.name] = check_regrowth(regrowth, middles, items, certified)
    prior.atomic_record(HERE / "audit.json", result)


if __name__ == "__main__":
    main()
