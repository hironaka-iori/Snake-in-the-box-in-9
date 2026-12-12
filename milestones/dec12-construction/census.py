"""Replay the single-colour extension and pair-intersection censuses."""

import argparse
import concurrent.futures
import hashlib
import json
import math
import subprocess
from collections import Counter
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CLASSES = "milestones/311-changing-a-parity-class/parity/classes.json"
METRICS = ("deletions", "passed_screen", "states", "graphs", "degree_tests", "branches", "orders")


def read(name):
    file = ROOT / name
    raw = file.read_bytes() if file.is_file() else subprocess.check_output(
        ["git", "-C", str(ROOT), "show", f"HEAD:{name}"]
    )
    return json.loads(raw)


def digest(value):
    data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def shape(path):
    def oriented(vertices):
        ids = {}
        return tuple(ids.setdefault(x ^ y, len(ids)) for x, y in zip(vertices, vertices[1:]))

    return min(oriented(path), oriented(path[::-1]))


def mask(vertices):
    return sum(1 << v for v in vertices)


def validate(path):
    sites = set(path)
    assert len(sites) == len(path) and min(path) >= 0 and max(path) < 512
    for i, v in enumerate(path):
        neighbours = {v ^ (1 << h) for h in range(9)} & sites
        assert neighbours == set(path[max(0, i - 1):i + 2]) - {v}


def image(path, source):
    perm, shift = source["permutation"], source["translation"]
    assert sorted(perm) == list(range(9)) and 0 <= shift < 512
    return [
        shift ^ sum(1 << j for i, j in enumerate(perm) if (v >> i) & 1)
        for v in path
    ]


def archive():
    paths = [r["vertex_sequence"] for r in read("work/bank9.json")]
    words = {shape(p): i for i, p in enumerate(paths)}
    assert len(words) == len(paths) == 131
    for path in paths:
        assert len(path) == 192
        validate(path)
        assert all(
            (((x ^ y).bit_count() == 1) == (j == i + 1))
            for i, x in enumerate(path) for j, y in enumerate(path) if i < j
        )
        # Neither end of any equality case admits a further step.
        for p in (path, path[::-1]):
            for h in range(9):
                w = p[0] ^ (1 << h)
                assert w in p or any((w ^ v).bit_count() == 1 for v in p[1:])

    classes = read(CLASSES)["classes"]
    assert len(classes) == 86
    covered = []
    donors = []
    for c in classes:
        sites = set(c["points"])
        assert len(sites) == 96
        sources = []
        for source in c["sources"]:
            i, side = source["donor"], source["side"]
            moved = image(paths[i], source)
            assert set(moved[side::2]) == sites
            sources.append((i, mask(moved)))
            covered.append((i, side))
        donors.append((sorted(sites), sources))
    assert sorted(covered) == [(i, s) for i in range(131) for s in range(2)]
    return paths, words, donors


def common_sets(paths, minimum):
    classes = {frozenset(p[s::2]) for p in paths for s in (0, 1)}
    assert len(classes) == 145
    common = {a & b for a, b in combinations(classes, 2) if len(a & b) >= minimum}
    return sorted(map(sorted, common), key=lambda row: (-len(row), row))


def solve(exe, sites, k, words, sources):
    data = " ".join(map(str, [k, len(sites), *sites])) + "\n"
    lines = subprocess.check_output([exe], input=data, text=True).splitlines()
    placements = {}
    fixed = set(sites)
    for line in lines:
        if not line.startswith("P "):
            continue
        _, v, flips = line.split()
        path = [int(v)]
        for h in flips:
            path.append(path[-1] ^ (1 << int(h)))
        validate(path)
        assert len(fixed.intersection(path)) == len(fixed) - k
        if len(path) >= 193 or shape(path) not in words:
            raise RuntimeError(f"New {len(path) - 1}-edge snake found: {path}")
        assert len(path) == 192
        sites_mask = mask(path)
        assert sites_mask not in placements
        placements[sites_mask] = words[shape(path)]

    status, *raw = lines[-1].split()
    counts = list(map(int, raw))
    assert status == "R" and len(counts) == len(METRICS)
    assert len(lines) == counts[-1] + 1 and counts[-1] == len(placements)
    assert counts[0] == math.comb(len(sites), k)
    if not k:
        assert placements
        assert all(placements[full] == i for i, full in sources)
    overlaps = {}
    for i, full in sources:
        for other, j in placements.items():
            if i != j:
                overlaps[i, j] = max(overlaps.get((i, j), 0), (full & other).bit_count())
    return counts, digest(sorted(placements.items())), overlaps


def components(pairs, n):
    nb = [set() for _ in range(n)]
    for i, j in pairs:
        nb[i].add(j)
        nb[j].add(i)
    remaining = set(range(n))
    out = []
    while remaining:
        visited, queue = set(), [min(remaining)]
        for x in queue:
            if x in visited:
                continue
            visited.add(x)
            queue.extend(nb[x] - visited)
        out.append(len(visited))
        remaining -= visited
    return sorted(out, reverse=True)


def histogram(values):
    return {str(v): n for v, n in sorted(Counter(values).items())}


def aggregate(records, ids):
    rows = [[i, *records[i][0], records[i][1]] for i in ids]
    totals = {k: sum(row[j] for row in rows) for j, k in enumerate(METRICS, 1)}
    return {"sources": len(rows), **totals, "rows_sha256": digest(rows)}


def summarise(jobs, answers, size, common):
    result = {}
    cumulative = {}
    for d in sorted({key[0] for key in jobs}, reverse=common):
        ids = sorted(i for level, i in jobs if level == d)
        records = {i: answers[d, i] for i in ids}
        row = aggregate(records, ids)
        if not common:
            layer = {}
            for _, _, pairs in records.values():
                for ij, overlap in pairs.items():
                    layer[ij] = max(layer.get(ij, 0), overlap)
            assert all(layer[j, i] == v for (i, j), v in layer.items())
            for ij, overlap in layer.items():
                cumulative[ij] = max(cumulative.get(ij, 0), overlap)
            # With greater total overlap, one of the two individual
            # overlaps must have reached the current single-colour cut.
            threshold = 191 - 2 * d
            best = [v for (i, j), v in cumulative.items() if i < j and v >= threshold]
            row.update(
                pairs_at_least_96_minus_d=len(cumulative) // 2,
                components=histogram(components(cumulative, size)),
                exact_total_overlap_at_least=threshold,
                exact_total_overlap_histogram=histogram(best),
                placements_sha256=digest(sorted(layer.items())),
            )
        result[str(d)] = row
    return result


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument("--workers", type=int, default=1)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--through", type=int, choices=range(7))
    group.add_argument("--common-min", type=int, choices=range(78, 96))
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    exe = args.solver.resolve(strict=True)
    paths, words, donors = archive()
    common = args.common_min is not None
    if common:
        sites = common_sets(paths, args.common_min)
        jobs = {(len(s), i): (s, 0, []) for i, s in enumerate(sites)}
    else:
        # Start the largest jobs first.
        order = [80, 82] + [i for i in range(len(donors)) if i not in (80, 82)]
        jobs = {
            (k, i): (donors[i][0], k, donors[i][1])
            for k in range(args.through, -1, -1) for i in order
        }
    answers = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        active = {
            pool.submit(solve, exe, sites, k, words, sources): key
            for key, (sites, k, sources) in jobs.items()
        }
        for job in concurrent.futures.as_completed(active):
            answers[active[job]] = job.result()
    result = summarise(jobs, answers, len(paths), common)
    if args.check:
        expected = json.loads(args.check.read_bytes())
        for k, entry in result.items():
            assert entry == expected[k], (k, entry, expected[k])
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
