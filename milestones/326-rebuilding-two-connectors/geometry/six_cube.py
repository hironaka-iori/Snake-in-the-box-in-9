"""Classify two two-edge returns around a longest possible native run in Q6."""
from collections import Counter
from itertools import combinations, groupby
from pathlib import Path
import json


def neighbours(v, n):
    return {v ^ (1 << bit) for bit in range(n)}


def closed(vertices, n):
    return set(vertices).union(*(neighbours(v, n) for v in vertices))


def native_cases():
    cube = set(range(32))
    counts = Counter()
    longest = []
    best = -1

    def visit(arm, used_axes):
        nonlocal best
        holes = cube - closed(arm, 5)
        triples = [(a, b, c) for b in sorted(holes)
                   for a, c in combinations(sorted(holes & neighbours(b, 5)), 2)]
        for first, second in combinations(triples, 2):
            if closed(first, 5).intersection(second):
                continue
            edges = len(arm) - 1
            counts[edges] += 1
            if edges > best:
                longest.clear()
                best = edges
            if edges == best:
                longest.append((arm, first, second))
        for axis in range(min(5, used_axes + 1)):
            v = arm[-1] ^ (1 << axis)
            if v not in arm and not neighbours(v, 5).intersection(arm[:-1]):
                visit(arm + (v,), max(used_axes, axis + 1))

    visit((0,), 0)
    return dict(sorted(counts.items())), longest


def mask(vertices):
    return sum(1 << v for v in vertices)


def classify(arm, first, second):
    fixed = set(arm + first + second)
    optional = set(range(32)) - closed(fixed, 5)
    interior = set(arm[1:-1]) | {first[1], second[1]}
    host = fixed | optional | {32 + v for v in range(32) if v not in interior}
    forced = fixed | {32 + p[i] for p in (first, second) for i in (0, -1)}
    adj = [mask(neighbours(v, 6) & host) for v in range(64)]
    best = {}
    counts = Counter()
    ends = Counter()

    def record(seq):
        runs = [list(group) for _, group in groupby(seq, lambda v: v >> 5)]
        indices = [i for i, r in enumerate(runs) if r[0] < 32 and len(r) >= 3]
        assert len(indices) == 3
        main_at = next(j for j, i in enumerate(indices) if len(runs[i]) == 7)
        connectors = [runs[i + 1] for i in indices[:-1]]
        assert all(v >= 32 for p in connectors for v in p)
        excesses = [len(p) - 1 - (p[0] ^ p[-1]).bit_count() for p in connectors]
        geodesics = excesses.count(0)
        edges = len(seq) - 1
        counts[edges] += 1
        ends[len(runs) - 1] += 1
        for key in ('overall', 'main_middle' if main_at == 1 else 'main_outer',
                    f'{geodesics}_geodesic', f'{len(runs)-1}_crossings',
                    'extra_native' if optional.intersection(seq) else 'exact_three_native'):
            if edges > best.get(key, {}).get('edges', -1):
                best[key] = dict(edges=edges, vertices=seq[:],
                                 connector_excess=excesses, main_index=main_at)

    required = mask(forced)
    permitted = mask(host)
    for start in sorted(host):
        seq = [start]

        def grow(v, available, missing):
            if not missing and start < v:
                record(seq)
            next_steps = adj[v] & available
            needed = adj[v] & missing
            if needed:
                if needed & (needed - 1):
                    return
                next_steps &= needed
            after = available & ~adj[v]
            while next_steps:
                b = next_steps & -next_steps
                next_steps ^= b
                w = b.bit_length() - 1
                seq.append(w)
                grow(w, after, missing & ~b)
                seq.pop()

        grow(start, permitted & ~(1 << start), required & ~(1 << start))

    for row in best.values():
        p = row['vertices']
        assert len(p) == len(set(p)) and forced.issubset(p)
        assert all(((u ^ p[j]).bit_count() == 1) == (j == i + 1)
                   for i, u in enumerate(p) for j in range(i + 1, len(p)))
    return dict(arm=arm, returns=[first, second], optional_native=sorted(optional),
                by_edges=dict(sorted(counts.items())), by_crossings=dict(sorted(ends.items())),
                maxima=best)


if __name__ == '__main__':
    counts, cases = native_cases()
    results = [classify(*c) for c in cases]
    maxima = {}
    for i, row in enumerate(results):
        for k, witness in row['maxima'].items():
            if witness['edges'] > maxima.get(k, {}).get('edges', -1):
                maxima[k] = dict(case=i, **witness)
    out = dict(native_census=counts, maximum_native_edges=max(counts), cases=results, maxima=maxima)
    Path(__file__).with_name('six-cube.json').write_text(
        json.dumps(out, separators=(',', ':')) + '\n', encoding='utf-8', newline='\n')
    print(counts, {k: r['edges'] for k, r in maxima.items()})
