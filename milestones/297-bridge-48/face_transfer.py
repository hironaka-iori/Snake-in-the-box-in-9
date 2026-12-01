"""Transfer published Q9 exclusions to exact occupied faces, including their forced neighbours."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, permutations
import json
from pathlib import Path
import sys

import face_rebuild


HERE = Path(__file__).resolve().parent
NEAR = [frozenset(v ^ (1 << a) for a in range(9)) for v in range(512)]
INPUTS = {}


def data(pattern, lines=False):
    path, = HERE.parent.glob(pattern)
    raw = path.read_bytes()
    INPUTS[str(path.relative_to(HERE.parent)).replace("\\", "/")] = sha256(raw).hexdigest()
    if lines:
        return [json.loads(line) for line in raw.splitlines()]
    return json.loads(raw)


def steps(vertices):
    return bytes((a ^ b).bit_length() - 1 for a, b in zip(vertices, vertices[1:]))


def normal(word):
    ids = {}
    return bytes(ids.setdefault(a, len(ids)) for a in word)


def signature(word):
    return min(normal(word), normal(word[::-1]))


def isometries(source, interval, fixed_axis=None):
    """Yield all completions of the witnessed coordinate bijection."""
    for reversed_source, original in ((False, source), (True, source[::-1])):
        mapping = {} if fixed_axis is None else {8: fixed_axis}
        for a, b in zip(steps(original), steps(interval)):
            if mapping.setdefault(a, b) != b:
                break
        else:
            if len(set(mapping.values())) != len(mapping):
                continue
            free = sorted(set(range(9)) - mapping.keys())
            for tail in permutations(sorted(set(range(9)) - set(mapping.values()))):
                perm = mapping | dict(zip(free, tail))
                order = [perm[i] for i in range(9)]
                shift = interval[0] ^ apply(original[0], order, 0)
                assert [apply(v, order, shift) for v in original] == interval
                yield reversed_source, order, shift


def apply(vertex, order, shift):
    return shift ^ sum(((vertex >> i) & 1) << a for i, a in enumerate(order))


def register(index, family, reference, blocks):
    main, *rest = sorted((s for s in blocks if s), key=len, reverse=True)
    word = steps(main)
    shape = signature(word)
    slot = index[len(word)][shape]
    if not rest and any(r[0] == family and not r[3] for r in slot):
        return
    slot.append((family, reference, main, [v for block in rest for v in block]))


def source_catalogues(bank):
    full, arms = (defaultdict(lambda: defaultdict(list)) for _ in range(2))
    def insert(ledger, family, source, path):
        register(ledger, family, source, [path])

    for rnd, file in [(280, "decisions.json"), (281, "windows.json"), (284, "decisions.json")]:
        for k, row in data(f"{rnd}*/{file}").items():
            cases = row.get("cases", {})
            solved = set(cases) == {"0", "1"} and all(v["status"] == "excluded" for v in cases.values())
            native = (rnd == 281 and row["status"] == "excluded" and
                      row["method"] == "two independent native searches" and
                      len(row["native"]) == 2 and all(v["status"] == "excluded" for v in row["native"].values()))
            if solved or native:
                insert(full, f"R{rnd}", f"{rnd}/{file}/{k}", row["core"])
    cover = data("282*/coverage.json")
    for k, row in data("282*/geometry.json").items():
        assert cover["rows"][k]["upper"] <= 191
        insert(full, "R282", f"282/geometry.json/{k}", row["middle"])

    for rnd, geometry, ledger in [(294, "middles", "middle-decisions"),
                                  (294, "short-middles", "short-middle-decisions"),
                                  (294, "changed-middles", "changed-middle-decisions"),
                                  (295, "connectors", "geodesic-face192")]:
        paths = data(f"{rnd}*/{geometry}.json")
        if "classes" in paths:
            paths = paths["classes"]
        for row in data(f"{rnd}*/{ledger}.jsonl", lines=True):
            if row.get("target") == 192 and row["status"] in {"excluded", "capacity"}:
                k = row["id"]
                path = paths[k]["path"]
                if row["status"] == "excluded":
                    assert row["blocks"] == [[0, len(path) - 1]]
                else:
                    assert row["edge_upper"] < 192
                insert(full, f"R{rnd}", f"{rnd}/{geometry}.json/{k} ({ledger}.jsonl)", path)

    summaries = data("292*/summary.json")["families"]
    changed = data("290*/seeds.json")["9"]["path"]
    for family, trim, width, stride, seeds in [
        ("191-t8-w48-s16-l192", 8, 48, 16, {name: p for name, (_, p) in bank.items()}),
        ("changed-9-t12-w72-s12-l192", 12, 72, 12, {"changed-9": changed})]:
        assert summaries[family]["counts"] == {"excluded": 9 * len(seeds)}
        for name, path in seeds.items():
            for start in range(trim, len(path) - trim - width + 1, stride):
                key = f"{name}-t{trim}-w{width}-s{start}"
                register(full, "R292", f"292/compact/{family}.jsonl/{key}",
                         [path[trim:start], path[start+width:len(path)-trim]])

    published = data("269*/archive.json")
    for name, example in published["examples"].items():
        axis, i, path = example["axis"], example["crossing_index"], example["vertices"]
        assert [j for j, a in enumerate(steps(path)) if a == axis] == [i]
        for side, arm in enumerate((path[:i+1], path[i+1:])):
            roots = example["arms"][side]
            assert all(r["edges"] == len(arm)-1 and r["upper"] < 192 for r in roots.values())
            proj = [(v & ((1 << axis)-1)) | ((v >> (axis+1)) << axis) for v in arm]
            insert(arms, "R269-whole", f"269/archive.json/examples/{name}/arms/{side}", proj)

    windows = data("266*/windows.json")
    summary = data("267*/summary.json")
    assert summary["covered_192"] == summary["all_endpoints"] == 148
    for k in windows["seeds"]:
        insert(arms, "R267", f"266/windows.json/paths/{k} (267/summary.json)", windows["paths"][k])

    for k, row in data("271*/intervals.json")["intervals"].items():
        assert row["ceiling"] <= 191 and not row["unclassified"]
        vertices = [0]
        for a in bytes.fromhex(k):
            vertices.append(vertices[-1] ^ (1 << a))
        insert(arms, "R271", f"271/intervals.json/intervals/{k}", vertices)

    assert data("252*/replay-68-192.json")["all_excluded"]
    refs = [(f"248/parents.json/rows/donor={r['donor_index']}", r["path"])
            for r in data("248*/parents.json")["rows"]]
    refs += [(f"249/geometry.json/corner_closure/new_shapes/{r['id']}", r["path"])
             for r in data("249*/geometry.json")["corner_closure"]["new_shapes"]]
    for name, path in refs:
        for i in range(len(path)-68):
            insert(arms, "R252-long", f"{name}/vertices[{i}:{i+69}] (252/replay-68-192.json)",
                   path[i:i+69])
    return full, arms


def components(vertices):
    unseen = set(vertices)
    near = {v: NEAR[v] & unseen for v in unseen}
    if any(len(nb) > 2 for nb in near.values()):
        return None
    paths = []
    for start in sorted(v for v in near if len(near[v]) < 2):
        if start not in unseen:
            continue
        path = []
        current = start
        while True:
            path.append(current)
            unseen.remove(current)
            onward = near[current] & unseen
            if not onward:
                break
            current, = onward
        paths.append(path)
    return None if unseen else paths


def matches(paths, pins, index, fixed_axis=None, whole=None, arm_min=0):
    found = {}
    for path in paths:
        word = steps(path)
        for n, shapes in index.items():
            for i in range(len(word)-n+1):
                for family, ref, main, other in shapes.get(signature(word[i:i+n]), ()):
                    if family in found or len(main) + len(other) > len(pins):
                        continue
                    if family == "R269-whole" and (whole is None or len(main) != whole):
                        continue
                    if family == "R252-long" and arm_min < 96:
                        continue
                    interval = path[i:i+n+1]
                    for rev, perm, shift in isometries(main, interval, fixed_axis):
                        if all(apply(v, perm, shift) in pins for v in other):
                            found[family] = dict(source=ref, reversed=rev, axes=perm, xor=shift,
                                                 first=interval[0], last=interval[-1], edges=n,
                                                 additional=len(other))
                            break
    return found


def propagate(pins, possible, stopped):
    """Use the specified frozen endpoints and the degree limits of an induced path."""
    pins, possible = set(pins), set(possible)
    while True:
        before = len(pins), len(possible)
        if not pins <= possible:
            return None
        available = {v: NEAR[v] & possible for v in possible}
        endpoints = stopped | {v for v in pins if len(available[v]) == 1}
        if len(endpoints) > 2:
            return None
        to_add = set()
        to_remove = set()
        for v, neighbours in available.items():
            low = 2 if len(endpoints) == 2 and v not in endpoints else 1
            high = 1 if v in endpoints else 2
            degree = len(neighbours & pins)
            if degree > high or len(neighbours) < low:
                if v in pins:
                    return None
                to_remove.add(v)
            elif v in pins:
                if degree == high:
                    to_remove |= neighbours - pins
                if len(neighbours) == low:
                    to_add |= neighbours
        pins.update(to_add)
        possible -= to_remove
        if not pins <= possible:
            return None
        if before == (len(pins), len(possible)):
            reached = {min(pins)}
            queue = list(reached)
            for v in queue:
                new = (NEAR[v] & possible) - reached
                reached |= new
                queue.extend(new)
            if not pins <= reached:
                return None
            return pins, reached


def capacity(possible):
    even = sum(v.bit_count() % 2 == 0 for v in possible)
    return min(len(possible), 2*min(even, len(possible)-even)+1) - 1


def branch(donor, axis, side, locked, pins, possible, ends, isolated, stop, full, arms):
    bit = 1 << axis
    crossing = (ends - stop) | isolated
    record = dict(stopped=sorted(stop | isolated), crossings=len(crossing))
    if not crossing:
        return record | dict(reason="contained-in-fixed-face", upper=len(locked)-1)
    result = propagate(pins | {v ^ bit for v in crossing},
                       possible - {v ^ bit for v in stop}, stop | isolated)
    if result is None:
        return record | dict(reason="forced-degree-or-connectivity")
    chosen, available = result
    upper = capacity(available)
    if upper < 192:
        return record | dict(reason="parity-capacity", upper=upper)
    paths = components(chosen)
    if paths is None:
        return record | dict(reason="forced-cycle-or-degree")
    hits = matches(paths, chosen, full)
    if len(crossing) == 1:
        fixed, = components(locked)
        edges = len(fixed)-1
        if edges+1+98 < 192:
            return record | dict(reason="opposite-Q8-maximum", upper=edges+1+98)
        hits |= matches([fixed], set(fixed), arms, axis, len(fixed), edges)
        opp = chosen - locked
        opp_paths = components(opp)
        hits |= {k+"-opposite": v for k, v in matches(opp_paths, opp, arms, axis,
                                                       arm_min=191-edges).items()}
    return record | (dict(reason="published-exclusion", matches=hits) if hits else dict(reason="open"))


def main():
    groups = data("297*/faces-archive.json")
    assert len(groups) == 1138 and sum(map(len, groups)) == 2358
    bank = face_rebuild.outside_inputs()
    assert len(bank) == 131
    full, arms = source_catalogues(bank)
    rows = {}
    groups_by_status, labelled = Counter(), Counter()
    branch_status = Counter()
    for i, group in enumerate(groups):
        name, axis, side = group[0]
        _, p = bank[name]
        locked = {v for v in p if (v >> axis) & 1 == side}
        pins, possible, ends, isolated = face_rebuild.region(9, p, [], axis, side)
        assert locked <= pins <= set(p) <= possible
        paths = components(pins)
        assert paths is not None
        hits = matches(paths, pins, full)
        record = dict(representative=group[0], occurrences=len(group), fixed=len(locked),
                      forced=len(pins), frozen_components=len(components(locked)), matches=hits)
        status = "open"
        if hits:
            status = "published-exclusion"
        elif len(ends) <= 4:
            branches = []
            for n in range(min(len(ends), 2-len(isolated))+1):
                for stopped in combinations(sorted(ends), n):
                    branches.append(branch(name, axis, side, locked, pins, possible, ends, isolated,
                                           set(stopped), full, arms))
            for b in branches:
                branch_status[(b["crossings"], b["reason"])] += 1
            record["branches"] = branches
            if all(b["reason"] != "open" for b in branches):
                status = "exhaustive-branch-exclusion"
        record["status"] = status
        rows[i] = record
        groups_by_status[status] += 1
        labelled[status] += len(group)
    output = dict(target_at_least=192, source_file_sha256=INPUTS, groups=groups_by_status,
                  labelled=labelled, branch_counts={f"{c}/{r}": n for (c,r),n in sorted(branch_status.items())},
                  records=rows)
    file = HERE / "face-transfers.json"
    pending = file.with_suffix(".tmp")
    pending.write_text(json.dumps(output, separators=(",", ":"))+"\n", encoding="utf8")
    pending.replace(file)
    print("Groups", dict(groups_by_status), "labelled", dict(labelled), "branches", output["branch_counts"])


LOW = [sum(1 << v for v in range(512) if not (v & (1 << j))) for j in range(9)]


def bitset(sites):
    return sum(1 << v for v in sites)


def translations(sites):
    """Entry x has bit u set precisely when u XOR x is a mandatory site."""
    table = [sites]
    for j, low in enumerate(LOW):
        bit = 1 << j
        table += [((mask & low) << bit) | ((mask & ~low) >> bit) for mask in table]
    return table


def sparse_order(anchors):
    # Pick a source origin and early coordinate directions containing many anchors.
    # This only orders the search. Every target direction and translation remains free.
    best = None
    for origin in sorted(anchors):
        offsets = [s ^ origin for s in anchors]
        counts = [0] * 512
        for delta in offsets:
            counts[delta] = 1
        for j in range(9):
            bit = 1 << j
            for mask in range(512):
                if mask & bit:
                    counts[mask] += counts[mask ^ bit]
        score = [()] * 512
        next_axis = [None] * 511
        for mask in reversed(range(511)):
            score[mask], next_axis[mask] = max(
                ((counts[t],) + score[t], j)
                for j in range(9) if not mask & (1 << j) for t in [mask | (1 << j)])
        if best is None or score[0] > best[0]:
            order = []
            mask = 0
            while mask != 511:
                j = next_axis[mask]
                order.append(j)
                mask |= 1 << j
            best = score[0], origin, order
    _, origin, order = best
    levels = [[] for _ in range(9)]
    for v in anchors:
        difference = v ^ origin
        local = sum(((difference >> a) & 1) << i for i, a in enumerate(order))
        if local:
            levels[local.bit_length()-1].append(local ^ (1 << (local.bit_length()-1)))
    return origin, order, levels


def sparse_images(anchors, plan, pins, only_one=False):
    origin, order, levels = plan
    translated = translations(pins)
    found = {}
    def visit(target_axes, unused, offsets, candidates):
        i = len(target_axes)
        for axis in unused:
            bit = 1 << axis
            shifts = candidates
            for local in levels[i]:
                shifts &= translated[offsets[local] | bit]
                if not shifts:
                    break
            if not shifts:
                continue
            chosen = target_axes + [axis]
            if i < 8:
                visit(chosen, unused - {axis}, offsets + [x | bit for x in offsets], shifts)
            else:
                perm = [0] * 9
                for a, b in zip(order, chosen):
                    perm[a] = b
                while shifts:
                    low = shifts & -shifts
                    shift = (low.bit_length()-1) ^ apply(origin, perm, 0)
                    placed = bitset(apply(v, perm, shift) for v in anchors)
                    assert placed & pins == placed and placed.bit_count() == len(anchors)
                    found.setdefault(placed, dict(axes=perm, xor=shift))
                    shifts -= low
                    if only_one:
                        return
            if only_one and found:
                return
    visit([], set(range(9)), [0], pins)
    return found


def sparse_main():
    groups = data("297*/faces-archive.json")
    primary = data("297*/face-transfers.json")["records"]
    assert len(primary) == len(groups) == 1138
    bank = face_rebuild.outside_inputs()
    source_rows = []
    for f in sorted(HERE.parent.glob("291*/full-cube/sparse/indices-*-loss-all-target-192.json")):
        r = data(str(f.relative_to(HERE.parent)))
        if r["status"] == "excluded" and r["loss"] is None and r["target"] == 192:
            source_rows.append((str(f.relative_to(HERE.parent)).replace("\\", "/"), r["anchors"],
                                sparse_order(r["anchors"])))
    assert sorted(len(s) for _,s,_ in source_rows) == [68,69]
    cached = {}

    def lookup(name, pins):
        target = bitset(pins)
        donor = bitset(bank[name][1])
        for k, (source, anchors, plan) in enumerate(source_rows):
            if len(anchors) > len(pins):
                continue
            if target & donor == target:
                key = name, k
                if key not in cached:
                    cached[key] = sparse_images(anchors, plan, donor)
                available = cached[key]
            else:
                available = sparse_images(anchors, plan, target, only_one=True)
            for placed, isometry in available.items():
                if placed & target == placed:
                    return dict(source=source, sites=len(anchors), **isometry)
        return None

    log = HERE/"face-sparse-transfers.jsonl"
    old = {r["group"]:r for r in map(json.loads, log.read_bytes().splitlines())} if log.exists() else {}
    first = int(sys.argv[2]) if len(sys.argv)>2 else 0
    last = min(len(groups), first+int(sys.argv[3])) if len(sys.argv)>3 else len(groups)
    with log.open("a", encoding="utf8") as output:
        for i in range(first, last):
            if i in old:
                continue
            name, axis, side = groups[i][0]
            _, p = bank[name]
            base = primary[str(i)]
            row = dict(group=i, labelled=len(groups[i]), source=name, axis=axis, side=side)
            if base["status"] != "open":
                row["status"] = "covered-by-first-pass"
            else:
                pins, possible, ends, isolated = face_rebuild.region(9, p, [], axis, side)
                hit = lookup(name, pins)
                if hit:
                    row.update(status="sparse-exclusion", match=hit)
                else:
                    row["status"] = "open"
                    branches = [b for b in base.get("branches", []) if b["reason"]=="open"]
                    hits = []
                    for case in branches:
                        stop = set(case["stopped"])-isolated
                        crossing = (ends-stop) | isolated
                        bit = 1 << axis
                        chosen, _ = propagate(pins | {v^bit for v in crossing},
                                              possible - {v^bit for v in stop}, stop | isolated)
                        witness = lookup(name, chosen)
                        if witness:
                            hits.append(dict(stopped=case["stopped"], match=witness))
                    if hits:
                        row["branch_matches"] = hits
                        if len(hits) == len(branches):
                            row["status"] = "sparse-branch-exclusion"
            print(json.dumps(row, separators=(",", ":")), file=output, flush=True)
            old[i] = row
    print("Sparse groups", dict(Counter(r["status"] for r in old.values())), "of", len(groups))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--sparse"]:
        sparse_main()
    else:
        main()
