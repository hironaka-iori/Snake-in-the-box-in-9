"""Check face equivalences by exhibited isometries and replay the threshold certificates."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from audit_threshold import HERE, PREV, constraints, cycle_is_forbidden, local, prior, published


def read(path):
    return json.loads(path.read_bytes())


def inputs(group):
    if group == "archive":
        bank = {name: (d, p, []) for name, (d, p) in prior.closure.donors().items()
                if name.startswith("191-")}
        assert len(bank) == 131 and all(d == 9 and len(p) == 192 for d, p, _ in bank.values())
    elif group == "controls":
        rows = read(HERE.parent/"248-rooted-arm-capacity"/"parents.json")["rows"]
        bank = {f"q8-{r['donor_index']}": (8, r["path"], []) for r in rows if r["edges"] == 96}
        carlson = read(HERE.parent/"276-partners-of-optimal-arms"/"input-arms.json")["published"]["Carlson"]
        bank["q8-98"] = (8, carlson["geometric_vertices"], [])
        assert len(bank) == 12 and len(bank["q8-98"][1]) == 99
    else:
        cores, _ = local.load_prefixes()
        bank = {}
        for name, file, category in [("donor190", "regrow.json", None),
                                     ("escaped181", "rebuild-targeted.json", "escaped"),
                                     ("escaped182", "rebuild-gaps.json", "escaped")]:
            best = json.loads(published(file))["bridges"]["48"]["best"]
            bank[name] = (9, (best if category is None else best[category])["path"], cores[48])
    for d, path, core in bank.values():
        prior.path_valid(path)
        assert max(path) < 1 << d
        assert not core or any(path[i:i+len(core)] in (core, core[::-1]) for i in range(len(path)-len(core)+1))
    return bank


def face_points(source, axis, side):
    _, path, _ = source
    mask = (1 << axis)-1
    return frozenset((v & mask) | ((v >> (axis+1)) << axis) for v in path if (v >> axis) & 1 == side)


def profiles(points, d):
    result = {}
    for u in points:
        counts = [0]*(d+1)
        for v in points:
            counts[(u ^ v).bit_count()] += 1
        result[u] = tuple(counts)
    return result


def distances_signature(profiles):
    return tuple(sorted(Counter(profiles.values()).items()))


def anchor_axes(origin, points, d):
    moved = [x ^ origin for x in points]
    rows = [[0]*(d+1) for _ in range(d)]
    for x in moved:
        weight = x.bit_count()
        for j in range(d):
            if x >> j & 1:
                rows[j][weight] += 1
    return moved, list(map(tuple, rows))


def permute(v, axes):
    return sum(((v >> i) & 1) << j for i, j in enumerate(axes))


def isometry(source, target, d, src_profile, dst_profile):
    if source == target:
        return 0, list(range(d))
    counts = Counter(dst_profile.values())
    v = min(source, key=lambda x: (counts[src_profile[x]], src_profile[x], x))
    moved, rows = anchor_axes(v, source, d)
    for w in sorted(u for u in target if dst_profile[u] == src_profile[v]):
        other, cols = anchor_axes(w, target, d)
        choices = {i: [j for j in range(d) if rows[i] == cols[j]] for i in range(d)}
        order = sorted(range(d), key=lambda i: (len(choices[i]), i))
        def extend(axes, used, partial):
            k = len(axes)
            if k == d:
                mapping = [0]*d
                for a, b in zip(order, axes):
                    mapping[a] = b
                shift = w ^ permute(v, mapping)
                if {shift ^ permute(x, mapping) for x in source} == target:
                    return shift, mapping
                return None
            i = order[k]
            for j in choices[i]:
                if j in used:
                    continue
                mask = sum(1 << b for b in (*axes, j))
                image = [y | (((x >> i) & 1) << j) for x, y in zip(moved, partial)]
                if Counter(image) == Counter(y & mask for y in other):
                    match = extend(axes+[j], used | {j}, image)
                    if match is not None:
                        return match
            return None
        match = extend([], set(), [0]*len(moved))
        if match is not None:
            return match
    return None


def catalogue(group, bank, groups):
    universe = {(name, axis, side) for name, (d, _, _) in bank.items()
                for axis in range(d) for side in (0, 1)}
    observed = [tuple(row) for bucket in groups for row in bucket]
    assert len(observed) == len(set(observed)) and set(observed) == universe
    witnesses = []
    collisions = defaultdict(list)
    for bucket in groups:
        name, axis, side = bucket[0]
        d = bank[name][0]-1
        rep = face_points(bank[name], axis, side)
        signature = profiles(rep, d)
        key = distances_signature(signature)
        if group != "bridge":
            for other, other_profile in collisions[key]:
                assert isometry(rep, other, d, signature, other_profile) is None
            collisions[key].append((rep, signature))
        else:
            assert len(bucket) == 1
        maps = []
        for name, axis, side in bucket:
            member = face_points(bank[name], axis, side)
            match = isometry(rep, member, d, signature, profiles(member, d)) if member != rep else (0, list(range(d)))
            assert match is not None
            shift, axes = match
            assert sorted(axes) == list(range(d))
            assert {shift ^ permute(x, axes) for x in rep} == member
            maps.append([shift, axes])
        witnesses.append(maps)
    result = dict(catalogue_sha256=sha256((HERE/f"faces-{group}.json").read_bytes()).hexdigest(),
                  representatives=len(groups), labelled=len(observed), maps=witnesses)
    prior.atomic_record(HERE/f"face-{group}-isometries.json", result)


def propagate(d, path, core, axis, side):
    bit = 1 << axis
    vertices = set(range(1 << d))
    near = [{v ^ (1 << j) for j in range(d)} for v in vertices]
    layer = {v for v in vertices if (v >> axis) & 1 == side}
    fixed = layer & set(path)
    by_degree = [{v for v in fixed if len(near[v] & fixed) == k} for k in (0, 1, 2)]
    isolated, ends, saturated = by_degree
    assert set.union(*by_degree) == fixed
    pins = fixed | set(core) | {v ^ bit for v in isolated}
    domain = (vertices - (layer-fixed)) - {v ^ bit for v in saturated}
    while True:
        original = len(pins), len(domain)
        degree = {u: len(near[u] & pins) for u in domain}
        if not pins <= domain or any(degree[u] > 2 for u in pins):
            return pins, set(), ends, isolated
        saturated = {u for u in pins if degree[u] == 2}
        domain -= {u for u in domain-pins if degree[u] >= 3 or near[u] & saturated}
        options = {u: near[u] & domain for u in domain}
        endpoints = [u for u in pins if len(options[u]) == 1]
        if len(endpoints) > 2 or any(not options[u] for u in pins):
            return pins, set(), ends, isolated
        pins.update(v for u in endpoints for v in options[u])
        if len(endpoints) == 2:
            new = {v for u in pins if len(options[u]) == 2 for v in options[u]}
            pins.update(new)
            domain -= {u for u in domain - pins if len(options[u]) < 2}
        seen = {min(pins)}
        queue = list(seen)
        for v in queue:
            new = (near[v] & domain) - seen
            seen.update(new)
            queue.extend(new)
        if not pins <= seen:
            return pins, set(), ends, isolated
        domain = seen
        if original == (len(pins), len(domain)):
            return pins, domain, ends, isolated


def inspect(row, bank, bucket, group, masks, checker, work):
    name, axis, side = bucket[0]
    assert (row["source"], row["axis"], row["side"]) == (name, axis, side)
    d, path, core = bank[name]
    target = row["target"]
    assert row["dimension"] == d and target > 1
    pins, possible, ends, isolated = propagate(d, path, core, axis, side)
    even = sum(v.bit_count() % 2 == 0 for v in possible)
    cap = min(len(possible), 2*min(even, len(possible)-even)+1)-1
    assert (len(possible), len(pins), cap) == (row["available"], row["forced"], row["edge_upper"])
    assert row["blocks"] == [[0,len(pins)-1]]
    if row["status"] == "capacity":
        assert cap < target
        return
    extra = masks[min(192, target)] if core and target >= 191 else set()
    if row["status"] == "pattern":
        assert frozenset(row["mask"]) in extra and set(row["mask"]) <= pins
        return
    # Each isolated frozen vertex must cross the face and be a path endpoint.
    # A degree-one frozen vertex whose opposite copy is absent is another endpoint.
    copies = {v ^ (1 << axis) for v in ends}
    budget = 2-len(isolated)-len(copies-possible)
    if row["status"] == "endpoints":
        assert budget < 0
        return
    if row["status"] == "cycle":
        cycle_is_forbidden(row["cycle"], pins)
        return
    selected = sorted(pins)
    with patch.object(prior.closure.degree_model, "possibilities", return_value=possible):
        f, x = prior.closure.degree_model.formula(selected, pins, d, target)
    f.at_most([-x[v] for v in sorted(copies & set(x))], budget)
    for cycle in prior.face_partition.small_cycles(d, possible):
        cycle_is_forbidden(cycle, possible)
        f.clauses.append(prior.closure.cube.cycle_clause(cycle, pins, x))
    if extra:
        f.clauses.extend(map(list, local.cuts_for(extra, pins, possible, x)))
    for cycle in row["cycles"]:
        cycle_is_forbidden(cycle, possible)
    with patch.object(prior, "HERE", HERE):
        prior.verify_decision(row, selected, False, "at-least", work, checker, f, x)
    if row["status"] == "witness":
        q = row["path"]
        assert min(q) >= 0 and max(q) < 1 << d
        assert {v for v in q if (v >> axis) & 1 == side} == {v for v in path if (v >> axis) & 1 == side}
        assert not core or any(q[i:i+len(core)] in (core, core[::-1]) for i in range(len(q)-len(core)+1))
        assert all(not m <= set(q) for m in extra)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("group", choices=("archive","bridge","controls"))
    ap.add_argument("--catalogue-only", action="store_true")
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--count", type=int)
    args = ap.parse_args()
    group = args.group
    bank = inputs(group)
    groups = read(HERE/f"faces-{group}.json")
    if args.catalogue_only:
        catalogue(group, bank, groups)
        print(group, "verified maps for", sum(map(len, groups)), "labelled faces", flush=True)
        return
    raw = (HERE/f"face-{group}.jsonl").read_bytes()
    rows = {}
    for line in raw.splitlines():
        r = json.loads(line)
        i = r["representative"]
        assert 0 <= i < len(groups) and r["id"] == f"{i}-{r['target']}"
        assert rows.get(r["id"], {}).get("status","open") == "open"
        rows[r["id"]] = r
    selected = [r for r in rows.values() if args.start <= r["representative"] <
                (len(groups) if args.count is None else args.start+args.count)]
    masks = constraints()[1] if group == "bridge" else {}
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        checker = prior.closure.cube.rebuild.masks.compilers(work)[0]
        for j,r in enumerate(selected):
            inspect(r, bank, groups[r["representative"]], group, masks, checker, work)
            if (j+1) % 100 == 0:
                print(group, j+1, "decisions checked", flush=True)
    proofs = {r["id"]:dict(status=r["status"], source=r["source"], digest=sha256(
        json.dumps(r,sort_keys=True,separators=(",",":")).encode()).hexdigest()) for r in selected}
    suffix = "audit" if args.start == 0 and args.count is None else f"audit-{args.start}-{args.count}"
    result = dict(ledger_sha256=sha256(raw).hexdigest(), decisions=proofs,
                  statuses=Counter(r["status"] for r in selected))
    for t in sorted({r["target"] for r in selected}):
        census = Counter()
        for r in selected:
            if r["target"] == t:
                census[r["status"]] += len(groups[r["representative"]])
        result.setdefault("labelled_counts_by_target", {})[t]=census
    prior.atomic_record(HERE/f"face-{group}-{suffix}.json", result)
    print(group, result["statuses"], result.get("labelled_counts_by_target", {}), flush=True)


if __name__ == "__main__":
    main()
