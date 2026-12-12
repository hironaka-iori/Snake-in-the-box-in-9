"""Find every closest placement of an unordered pair of archived records."""
import argparse
import concurrent.futures
import json
import subprocess
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from census import archive, digest, histogram, image, mask, read
from crosscheck import recover


def alignments(exe, paths):
    raw = "\n".join(" ".join(map(str, p)) for p in paths)
    lines = subprocess.check_output([exe], input=raw, text=True).splitlines()
    frames = defaultdict(set)
    overlap = {}
    for line in lines:
        left, right, n, t, digits = line.split()
        i, j, n, t = map(int, (left, right, n, t))
        assert i < j and n == overlap.setdefault((i, j), n)
        assert (t, digits) not in frames[i, j]
        frames[i, j].add((t, digits))
    assert set(frames) == set(combinations(range(131), 2))

    # Compare every cross-group maximum and its number of placements with
    # the previous independent census in the parity-indexed coordinate frame.
    catalogue = read("milestones/311-changing-a-parity-class/parity/separation/"
                     "joint-0-127-v-127-131-p0-362880-u237-at124.json")
    cross = {(r["left"], r["right"]): r for r in catalogue["near_pairs"]}
    assert set(cross) == {(i, j) for i in range(127) for j in range(127, 131)}
    for pair, row in cross.items():
        assert row["maximum"] == overlap[pair]
        assert row["attaining_placements"] == len(frames[pair])

    for i, j in sorted(frames):
        for shift, digits in sorted(frames[i, j]):
            moved = image(paths[j], {"permutation": list(map(int, digits)), "translation": shift})
            common = set(paths[i]) & set(moved)
            assert len(common) == overlap[i, j]
            yield i, j, shift, digits, common


def sites_of(value):
    return [i for i in range(512) if (value >> i) & 1]


def minimal(values):
    small = []
    for a in sorted(values, key=lambda x: (x.bit_count(), x)):
        if not any((a & b) == b for b in small):
            small.append(a)
    return small


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--frames-only", action="store_true")
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    paths, words, _ = archive()
    overlaps = defaultdict(dict)
    frames = defaultdict(list)
    required = set()
    largest_cross = []
    for i, j, t, digits, common in alignments(args.solver.resolve(strict=True), paths):
        group = "cross" if i < 127 <= j else ("large" if j < 127 else "small")
        overlaps[group][i, j] = len(common)
        if group == "cross" and len(common) == 130:
            largest_cross.append((i, j, sorted(common)))
        frames[group].append((i, j, t, digits))
        even = sum(v.bit_count() % 2 == 0 for v in common)
        if max(even, len(common) - even) < 92:
            required.add(mask(common))
    summary = {}
    for group, data in sorted(overlaps.items()):
        summary[group] = dict(
            pairs=len(data), total_overlap=histogram(data.values()),
            frames=len(frames[group]), frames_sha256=digest(frames[group]),
        )
    smallest = min(overlaps["large"].values())
    summary["large"]["attaining_smallest"] = [
        (i, j, t, p) for i, j, t, p in frames["large"] if overlaps["large"][i, j] == smallest
    ]
    cores = minimal(required)
    summary["remaining"] = dict(
        distinct=len(required), minimal=len(cores),
        sizes=histogram(x.bit_count() for x in cores),
    )
    if not args.frames_only:
        def decide(a):
            n, key, _ = recover(sites_of(a), words)
            assert n >= 2
            return a, n, key

        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            results = list(pool.map(decide, cores))
        summary["remaining"].update(
            labelled_orders=sum(n for _, n, _ in results), rows_sha256=digest(results)
        )
        summary["cross"]["at_130"] = [
            (i, j, recover(sites, words)[0]) for i, j, sites in largest_cross
        ]
    if args.check:
        assert json.loads(json.dumps(summary)) == json.loads(args.check.read_bytes())
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
