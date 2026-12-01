"""Rebuild each switch-case formula and independently maximise occupancy on its four-faces."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from prefix_branch_audit import HERE, local, prior
from patterns_audit import audit as check_patterns
from switch_audit import NEAR, audit as check_switch, reachable
import switch_cases


@lru_cache(maxsize=None)
def optional_cap(bits, fixed):
    assert fixed & ~bits == 0
    table = prior.face_table()
    assert table[fixed] == fixed.bit_count()
    optional = bits ^ fixed
    size = 0
    sub = optional
    while sub:
        selected = sub | fixed
        if sub.bit_count() > size and table[selected] == selected.bit_count():
            size = sub.bit_count()
        sub = (sub-1) & optional
    return size


def region(pins):
    degree = [len(ns & pins) for ns in NEAR]
    saturated = {v for v in pins if degree[v] == 2}
    allowed = pins | {v for v in range(512) if degree[v] <= 2 and not NEAR[v] & saturated}
    seen = {min(pins)}
    todo = list(seen)
    for u in todo:
        new = (NEAR[u] & allowed) - seen
        seen.update(new)
        todo.extend(new)
    assert pins <= seen
    return seen


@lru_cache(maxsize=None)
def geometry(core, nn, step, onward):
    seq = core + (56,) + nn + tuple(v for v in (step, onward) if v is not None and v >= 0)
    pins = set(seq)
    blocked = {40, 58} - set(nn)
    if step is not None:
        blocked |= NEAR[40] - {56, step}
    if onward is not None:
        blocked |= NEAR[8] - {40, onward}
    possible = (reachable(core) & region(pins)) - blocked
    assert pins <= possible
    upper, parts = switch_cases.partition(possible, pins)
    covered = set()
    faces = []
    for cube, bits, fixed, claimed in parts:
        assert len(set(cube)) == len(cube) == 16 and not covered.intersection(cube)
        covered.update(cube)
        assert all(((u ^ v).bit_count() == 1) == ((i ^ j).bit_count() == 1)
                   for i, u in enumerate(cube) for j, v in enumerate(cube))
        assert bits == sum(1 << i for i, v in enumerate(cube) if v in possible)
        assert fixed == sum(1 << i for i, v in enumerate(cube) if v in pins)
        cap = optional_cap(bits, fixed)
        assert cap == claimed
        faces.append((cube, bits, fixed, cap))
    assert covered == set(range(512)) and upper == sum(f[3] for f in faces)
    return list(seq), pins, blocked, possible, faces, upper+len(pins)-1


def replay(r, core, items, certified, extras, work, checker, prefix_masks):
    nn = tuple(r["neighbours"])
    step = r.get("step")
    onward = r.get("onward")
    target = r["target"]
    assert r["bridge"] == 305 and r["dimension"] == 9 and nn in ((40,), (58,), (40,58))
    assert step is None or (40 in nn and step in (-1, 8, 41, 42, 296))
    assert onward is None or (step == 8 and onward in (-1, 0, 12, 264))
    key = "305-"+"-".join(map(str, nn))+f"-{target}"+("" if step is None else f"-step{step}")
    assert r["id"] == key + ("" if onward is None else f"-next{onward}")
    snap = tuple(r["certified_prefixes"])
    assert list(snap) == sorted(set(snap)) and set(snap) <= certified
    count = 1 + len(nn) + sum(v is not None and v >= 0 for v in (step, onward))
    assert r["blocks"] == [[0, len(core)-1]] + [[i,i] for i in range(len(core),len(core)+count)]
    if step == -1 and nn == (40,):
        assert r["status"] == "sealed-pair" and {40,56}.isdisjoint(core)
        return
    if step == 42 and nn == (40,58):
        square = {40,42,56,58}
        assert r["status"] == "square" and all(len(NEAR[v] & square) == 2 for v in square)
        return
    if onward == -1 and nn == (40,):
        assert step == 8 and r["status"] == "sealed-arm" and {8,40,56}.isdisjoint(core)
        assert NEAR[8] & {40,56} == {40} and NEAR[56] & {40,8} == {40}
        return
    seq, pins, blocked, possible, faces, upper = geometry(tuple(core), nn, step, onward)
    assert r["edge_upper"] == upper
    if r["status"] == "capacity":
        assert upper < target
        return
    with patch.object(prior.closure.degree_model, "possibilities", return_value=possible):
        f, x = prior.closure.degree_model.formula(seq, pins, 9, target)
    if step is not None:
        for cycle in prior.face_partition.small_cycles(9, possible):
            f.clauses.append(prior.closure.cube.cycle_clause(cycle, pins, x))
    masks = set()
    if target >= 191:
        if snap not in prefix_masks:
            prefix_masks[snap] = local.inherited_masks(items, 305, snap)
        masks = prefix_masks[snap] | extras[min(target, 192)]
        f.clauses.extend(map(list, local.cuts_for(masks, pins, possible, x)))
    deficit = []
    for cube, bits, fixed, cap in faces:
        indices = [i for i in range(16) if (bits & ~fixed) >> i & 1]
        if not indices:
            continue
        values = [x[cube[i]] for i in indices]
        counts = prior.closure.cube.thresholds(f, values, cap+1)
        if cap < len(values):
            f.clauses.append([-counts[cap]])
            for i, lit in zip(indices, values):
                reduced = optional_cap(bits ^ (1 << i), fixed)
                if reduced < cap:
                    f.clauses.append([-counts[reduced], lit])
        deficit.extend(-v for v in counts[:cap])
    f.at_most(deficit, len(deficit)-(target+1-len(pins)))
    with patch.object(prior, "HERE", HERE):
        prior.verify_decision(r, seq, False, "at-least", work, checker, f, x)
    if r["status"] == "witness":
        path = r["path"]
        assert blocked.isdisjoint(path) and all(not m <= set(path) for m in masks)
        assert any(path[i:i+len(core)] in (core, core[::-1]) for i in range(len(path)-len(core)+1))
        selected = set(path)
        assert NEAR[56] & selected == set(nn)
        if step is not None:
            assert NEAR[40] & selected == ({56} if step == -1 else {56,step})
        if onward is not None:
            assert NEAR[8] & selected == ({40} if onward == -1 else {40,onward})


def main():
    middles, items = local.load_prefixes()
    core = middles[305]
    observed = check_switch()
    assert observed["possible_neighbours_of_56"] == [40,58]
    options = sorted(NEAR[40] & reachable(core) - {56})
    assert options == [8, 41, 42, 296]
    onward_options = sorted((NEAR[8] & reachable(core)) - {40})
    assert onward_options == [0, 12, 264]
    check_patterns()
    extras = {t: {frozenset(x["left"]+x["right"]) for x in
                  json.loads((HERE/f"patterns{t}.json").read_bytes())["bridges"]["305"]["minimal"]}
              for t in (191,192)}
    prefix = (HERE/"prefix-191.jsonl").read_bytes()
    certified = set()
    rows = {}
    manifests = {}
    prefix_masks = {}
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        checker = prior.closure.cube.rebuild.masks.compilers(work)[0]
        for r in map(json.loads, prefix.splitlines()):
            if r["status"] == "excluded":
                k = r["id"]
                n, old, p, examples = items[k]
                b = examples[0][0]
                snap = r["certified_prefixes"]
                assert n == 8 and old == "open" and r["target"] == 191 and k not in certified
                assert set(snap) <= certified
                local.check_row(r, p, b, local.inherited_masks(items, b, snap), work, checker)
                certified.add(k)
        for name in ("switch-cases.jsonl", "switch-step40.jsonl", "switch-step8.jsonl"):
            file = HERE / name
            if not file.exists():
                continue
            raw = file.read_bytes()
            latest = {r["id"]:r for r in map(json.loads, raw.splitlines())}
            for k, r in latest.items():
                assert ("step" in r) == (name != "switch-cases.jsonl") and k not in rows
                assert ("onward" in r) == (name == "switch-step8.jsonl")
                replay(r, core, items, certified, extras, work, checker, prefix_masks)
            rows.update(latest)
            manifests[name] = dict(sha256=sha256(raw).hexdigest(), statuses=Counter(r["status"] for r in latest.values()))
    cover = {}
    for t in sorted({r["target"] for r in rows.values()}):
        cases = {}
        frontier8 = {}
        for nn in ((40,), (58,), (40,58)):
            available = [r for r in rows.values() if tuple(r["neighbours"]) == nn and r["target"] <= t]
            proved = [r for r in available if r["status"] in ("excluded","capacity","sealed-pair","sealed-arm","square")]
            done = {r.get("step") for r in proved if "onward" not in r}
            next_done = {r["onward"] for r in proved if "onward" in r}
            if {-1,*onward_options} <= next_done:
                done.add(8)
            decided = None in done or (40 in nn and {-1,*options} <= done)
            label = "-".join(map(str, nn))
            cases[label] = "excluded" if decided else "unresolved"
            if 40 in nn and not decided and 8 not in done:
                frontier8[label] = sorted({-1,*onward_options}-next_done)
        cover[t] = dict(neighbours_of_56=cases, all_excluded=all(s == "excluded" for s in cases.values()),
                        unresolved_onward_at_8=frontier8)
    print(json.dumps(dict(prefix_ledger_sha256=sha256(prefix).hexdigest(), step_options=options, onward_options=onward_options,
                          ledgers=manifests, cover=cover), indent=2))


if __name__ == "__main__":
    main()
