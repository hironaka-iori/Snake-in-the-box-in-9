"""Independently count the lifts of a fixed walk by traversing its parity graph."""
import argparse
from collections import Counter, defaultdict
from csv import DictReader
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from itertools import combinations
import json
from pathlib import Path
from zipfile import ZipFile

from witness_audit import HERE, PREVIOUS, ROOT, archive, check_path, inspect, masks, read, shape


@lru_cache(maxsize=100)
def quotient_graph(dimension, mask):
    assert mask.bit_count() == 2 and 0 < mask < (1 << dimension)
    projection = [min(v, v ^ mask) for v in range(1 << dimension)]
    nearby = {q: {projection[q ^ (1 << axis)] for axis in range(dimension)} for q in set(projection)}
    return projection, nearby


def count_free(walk, dimension, mask, anchors):
    """Return the number of free binary choices, or None if no lift exists."""
    projection, nearby = quotient_graph(dimension, mask)
    assert all(0 <= v < len(projection) for v in walk)
    fibres = [projection[v] for v in walk]
    occurrences = defaultdict(list)
    for i, q in enumerate(fibres):
        occurrences[q].append(i)
        if len(occurrences[q]) > 2 or (i and fibres[i-1] not in nearby[q]):
            return None

    edges = [[] for _ in walk]
    for i, q in enumerate(fibres):
        for other in nearby[q] | {q}:
            for j in occurrences[other]:
                if j <= i:
                    continue
                delta = q ^ other
                distances = (delta.bit_count(), (delta ^ mask).bit_count())
                valid = [k for k, dist in enumerate(distances)
                         if (dist == 1 if j == i+1 else dist >= 2)]
                if not valid:
                    return None
                if len(valid) == 1:
                    bit, = valid
                    edges[i].append((j, bit))
                    edges[j].append((i, bit))

    required = {}
    for i, v in anchors.items():
        assert 0 <= i < len(walk) and 0 <= v < len(projection)
        if projection[v] != fibres[i]:
            return None
        required[i] = int(v != fibres[i])
    signs = {}
    free = 0
    for start in range(len(walk)):
        if start in signs:
            continue
        signs[start] = 0
        todo = [start]
        orientation = None
        for i in todo:
            if i in required:
                fixed = required[i] ^ signs[i]
                if orientation is not None and fixed != orientation:
                    return None
                orientation = fixed
            for j, bit in edges[i]:
                value = signs[i] ^ bit
                if j in signs:
                    if signs[j] != value:
                        return None
                else:
                    signs[j] = value
                    todo.append(j)
        free += orientation is None
    return free


@lru_cache(maxsize=1)
def sources190():
    with ZipFile(ROOT / "work/record_snakes.csv.zip") as bundle:
        raw = bundle.read("snakes_dim9_190.csv")
    return [list(map(int, r["vertices"].split())) for r in DictReader(StringIO(raw.decode("utf8")))]


@lru_cache(maxsize=None)
def source_path(source, bridge):
    if source == "donor":
        classes = read(HERE.parent / "294-wider-free-block/short-middles.json")["classes"]
        entry, = (r for r in classes.values() if len(r["path"]) == 81)
        assert entry["donor"] == "190-153"
        p = [entry["translation"] ^ sum(1 << k for j, k in enumerate(entry["perm"]) if v & (1 << j))
             for v in sources190()[153]]
        lo, hi = entry["indices"]
        assert p[lo:hi+1] == entry["path"]
        p[p.index(48, lo, hi+1)] = bridge
        return p
    if source == "repair":
        return next(r["path"] for r in map(json.loads, (PREVIOUS / "repair.jsonl").read_bytes().splitlines())
                    if r.get("length") == 185)
    return read(HERE / f"{source}.json")["bridges"][str(bridge)]["best"]["path"]


def locate(path, core):
    return next((i for i in range(len(path)-len(core)+1) if path[i:i+len(core)] == core), None)


def archive_path(name):
    if name.startswith("190-"):
        return 9, sources190()[int(name[4:])]
    if name.startswith("191-"):
        return 9, read(ROOT / "work/bank9.json")[int(name[4:])]["vertex_sequence"]
    if name.startswith("q8-96-"):
        rows = read(HERE.parent / "248-rooted-arm-capacity/parents.json")["rows"]
        return 8, next(r["path"] for r in rows if r["edges"] == 96 and r["donor_index"] == int(name[6:]))
    assert name.startswith("q8-98-")
    rows = read(HERE.parent / "276-partners-of-optimal-arms/input-arms.json")["published"]
    return 8, rows[name[6:]]["geometric_vertices"]


def audit_gap_row(r, cores, snapshots, records):
    w = r["best"]
    b = r["bridge"]
    path = w["path"]
    m = w["mask"]
    lo, hi = r["gap"]
    assert m in r["mask_order"] and m in {entry[0] for entry in r["cases"]}
    if r["source"].startswith("archive-"):
        dimension, source = archive_path(r["source"][8:])
        check_path(path)
        info = dict(edges=len(path)-1, archive_matches=records.get(shape(path), []) if dimension == 9 else None)
        fixed = {}
        escaped = True
    else:
        dimension = 9
        core = cores[b]
        source = source_path(r["source"], b)
        if locate(source, core) is None:
            source = source[::-1]
        a = locate(source, core)
        assert a is not None and not any(lo < i < hi for i in range(a, a+len(core)))
        snap = tuple(r["certified_prefixes"])
        if snap not in snapshots:
            snapshots[snap] = masks(snap)
        info = inspect(path, core, snapshots[snap][b], records)
        h = info["contained_masks"]
        escaped = not any(h.get(k, 0) for k in ("round295_8", "round295_16", "round296_8"))
        fixed = {i if i <= lo else i+len(path)-len(source): source[i] for i in range(a, a+len(core))}
    assert 0 <= lo < hi < len(source)
    assert r["threshold"] <= w["edges"] == len(path)-1 <= len(source)-1+r["gain"]
    assert w["escaped"] == escaped and (not r.get("require_escape", False) or escaped)
    pi, _ = quotient_graph(dimension, m)
    left = slice(0, lo+1)
    assert list(map(pi.__getitem__, source[left])) == list(map(pi.__getitem__, path[left]))
    assert list(map(pi.__getitem__, source[hi:])) == list(map(pi.__getitem__, path[hi+len(path)-len(source):]))
    assert all(path[i] == v for i, v in fixed.items())
    assert count_free(path, dimension, m, fixed) == w["free_components"]
    return dict(info, gap=[lo, hi], mask=m, free_components=w["free_components"])


def controls():
    parents = read(HERE.parent / "248-rooted-arm-capacity/parents.json")["rows"]
    published = read(HERE.parent / "276-partners-of-optimal-arms/input-arms.json")["published"]
    inputs = [(f"Q8-96-{r['donor_index']}", 8, r["path"]) for r in parents if r["edges"] == 96]
    assert shape(published["Carlson"]["geometric_vertices"]) == shape(published["Rokicki"]["geometric_vertices"])
    inputs += [("Q8-98-Carlson", 8, published["Carlson"]["geometric_vertices"]),
               ("Q9-190-153", 9, sources190()[153]), ("Q9-191-9", 9, read(ROOT / "work/bank9.json")[9]["vertex_sequence"])]
    result = {}
    for label, dimension, path in inputs:
        check_path(path)
        histogram = Counter()
        for a, b in combinations(range(dimension), 2):
            mask = (1 << a) + (1 << b)
            n = count_free(path, dimension, mask, {})
            assert n is not None
            histogram[n] += 1
        result[label] = dict(sorted(histogram.items()))
    carlson = published["Carlson"]["geometric_vertices"]
    matched = {}
    for row in parents:
        if row["edges"] != 96:
            continue
        for start in range(3):
            window = carlson[start:start+97]
            if shape(window) != shape(row["path"]):
                continue
            counts = Counter()
            anchors = dict(enumerate(window, start))
            for a, b in combinations(range(8), 2):
                free = count_free(carlson, 8, (1 << a) + (1 << b), anchors)
                assert free is not None
                counts[free] += 1
            matched[row["donor_index"]] = dict(left_added=start, right_added=2-start,
                                               anchored_free_components=dict(sorted(counts.items())))
    assert set(matched) == {15, 16, 17}
    return dict(unanchored_free_components=result, windows_of_carlson_98=matched)


def audit_files(files):
    cases = read(PREVIOUS / "connectors.json")["classes"]
    cores = {o["interior"][0]: c["path"] for c in cases.values() for o in c["occurrences"]
             if o["pair"] == "88-forward-reverse" and len(o["interior"]) == 1}
    assert cores.keys() == {48, 305}
    records = archive()
    snapshots = {}
    results = {}
    for file in files:
        raw = file.read_bytes()
        rows = list(map(json.loads, raw.splitlines()))
        if file.name.startswith("gap-"):
            checked = [audit_gap_row(r, cores, snapshots, records) for r in rows if r["best"]]
            results[file.name] = dict(input_sha256=sha256(raw).hexdigest(), rows=len(rows),
                                      explicit_witnesses=checked)
            continue
        stats = Counter()
        maxima = {}
        witnesses = {}
        seen = set()
        for r in rows:
            bridge = r["bridge"]
            m = r["mask"]
            core = cores[bridge]
            trim_left, trim_right = r["trim"]
            key = (r["source"], bridge, m, trim_left, trim_right)
            assert key not in seen and min(trim_left, trim_right) >= 0
            seen.add(key)
            source = source_path(r["source"], bridge)
            if locate(source, core) is None:
                source = source[::-1]
            backbone = source[trim_left:len(source)-trim_right]
            assert backbone == r["backbone"]
            a = locate(backbone, core)
            assert a is not None
            anchors = {a+j: v for j, v in enumerate(core)}
            n = count_free(backbone, 9, m, anchors)
            assert n == r["root_free_components"]
            stats["inconsistent_backbones"] += n is None
            snap = tuple(r["certified_prefixes"])
            if snap not in snapshots:
                snapshots[snap] = masks(snap)
            projection, _ = quotient_graph(9, m)
            for kind in ("best", "best_escaped"):
                w = r[kind]
                if w is None:
                    assert n is None or kind == "best_escaped"
                    continue
                assert n is not None
                path, l, t = w["path"], w["left"], w["right"]
                assert min(l, t) >= 0 and l+t <= r["depth"]
                assert len(path) == l+len(backbone)+t and w["edges"] == len(path)-1
                assert [projection[v] for v in backbone] == [projection[v] for v in path[l:l+len(backbone)]]
                pinned = {i+l: v for i, v in anchors.items()}
                assert all(path[i] == v for i, v in pinned.items())
                assert count_free(path, 9, m, pinned) == w["free_components"]
                wk = (bridge, snap, tuple(path))
                if wk not in witnesses:
                    witnesses[wk] = inspect(path, core, snapshots[snap][bridge], records)
                info = witnesses[wk]
                conflicts = info["contained_masks"]
                escaped = not any(conflicts.get(k, 0) for k in ("round295_8", "round295_16", "round296_8"))
                assert escaped == w["escaped"] and (kind != "best_escaped" or escaped)
                stats["witness_occurrences"] += 1
                if kind not in maxima or info["edges"] > maxima[kind]["edges"]:
                    maxima[kind] = dict(info, source=r["source"], bridge=bridge, mask=m, trim=r["trim"])
            if r["best_escaped"]:
                assert r["best"]["edges"] >= r["best_escaped"]["edges"]
        results[file.name] = dict(input_sha256=sha256(raw).hexdigest(), rows=len(rows),
                                  unique_labelled_witnesses=len(witnesses), **stats, maxima=maxima)
    return results


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="*", type=Path)
    ap.add_argument("--controls", action="store_true")
    args = ap.parse_args()
    files = args.files or sorted([*HERE.glob("fold-*.jsonl"), *HERE.glob("gap-*.jsonl")])
    result = controls() if args.controls else audit_files(files)
    print(json.dumps(result, indent=2))
