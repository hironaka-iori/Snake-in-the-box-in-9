"""Independent catalogue enumeration and tests against archived paths."""
import argparse
from collections import Counter
from itertools import combinations
import gzip
import json

from solve import A, B, SHORT, LONG, LFILE, CENSUS, choices, groups, runs, verify, encode, run, enumerate_paths


def adjacent(v, w):
    return (v ^ w).bit_count() == 1


def compartments():
    arms = A+B
    for p in (A, B):
        verify(p)
    assert not any(adjacent(a, b) or a == b for a in A for b in B)
    free = {v for v in range(256) if all((v ^ w).bit_count() >= 2 for w in arms)}
    parts = []
    while free:
        queue = [free.pop()]
        for u in queue:
            new = {v for v in free if adjacent(u, v)}
            queue.extend(new)
            free -= new
        parts.append(sorted(queue))
    parts.sort(key=len)
    assert list(map(len, parts)) == [18, 59]
    assert parts == [sorted(c['sites']) for c in CENSUS['regions']]
    return parts


def census():
    short, large = compartments()
    for labels, target, expected in [(short, 13, [SHORT]), (large, 34, LONG)]:
        counts, long = enumerate_paths(labels, target)
        length = max(i for i, total in enumerate(counts) if total)
        assert [list(p) for p in long if len(p) == target+1] == sorted(expected)
        assert length == (13 if labels == short else 35)
        print(len(labels), 'sites,', sum(counts), 'oriented paths,',
              sorted(Counter(len(p)-1 for p in long).items()), flush=True)


def geometry():
    short, large = compartments()
    verify(SHORT)
    assert len(SHORT) == 14 and set(SHORT) <= set(short)
    assert len(LONG) == 3580 and len({frozenset(p) for p in LONG}) == len(LONG)
    assert len(groups()) == 386
    total = Counter()
    edge = []
    extension = []
    for i, path in enumerate(LONG):
        verify(path)
        assert len(path) == 35 and set(path) <= set(large) and path[0] < path[-1]
        base = set(A+B+SHORT+path)
        assert len(base) == sum(map(len, runs(i)))
        degree = {v: sum(adjacent(v, u) for u in base) for v in base}
        assert all(degree[v] == (1 if v in (p[0], p[-1]) else 2)
                   for p in runs(i) for v in p)
        for v in (SHORT[0], SHORT[-1], path[0], path[-1]):
            degree[v] += 1
        extras = {v for v in range(256) if v not in base
                  and all(degree[u] < 2 or not adjacent(v, u) for u in base)}
        assert extras == choices(i)[1]
        for v in extras:
            near = {u for u in base if adjacent(u, v)}
            assert near == ({34} if v == 42 else {201} if v in (73,193) else set())
        pairs = {(a, b) for a, b in combinations(sorted(extras), 2) if adjacent(a, b)}
        assert pairs <= {(69, 77)}
        if pairs:
            edge.append(i)
        if 73 in extras:
            extension.append(i)
        for n in range(len(extras)+1):
            for s in combinations(sorted(extras), n):
                if 73 in s and 193 in s:
                    continue
                detached = set(s) - {42, 73, 193}
                endpoints = len(detached) - int({69, 77} <= detached)
                if endpoints <= 2:
                    total[42 in s, 193 in s or 73 in s, len(detached)] += 1
    assert sum(total.values()) == 10620
    print('Native supports', sum(total.values()), sorted(total.items()))
    print('69-77', edge, '73', extension)


def controls(cadical):
    examples = json.loads(gzip.decompress((LFILE.parent/'witnesses.json.gz').read_bytes()))
    lookup = {frozenset(A+B+SHORT+[42]+p): i for i,p in enumerate(LONG)}
    tested = Counter()
    expected = groups()
    for path in examples.values():
        verify(path)
        support = set(path)
        index = lookup[frozenset(u for u in support if u < 256)]
        p = LONG[index]
        assert {v+256 for v in (SHORT[0], SHORT[-1], p[0], p[-1])} <= support
        if cadical:
            f, x, sel, _ = encode(expected[p[0],p[-1]], len(path)-1)
            f.add(sel[index])
            for v, lit in x.items():
                f.add(lit if v in support else -lit)
            model, stats = run(cadical, f.dimacs())
            assert model is not None
        tested[len(path)-1] += 1
    assert tested == {188:14, 189:8}
    print('Verified paths', sorted(tested.items()), 'SAT controls', bool(cadical))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--cadical')
    parser.add_argument('--enumerate', action='store_true')
    args = parser.parse_args()
    controls(args.cadical)
    geometry()
    if args.enumerate:
        census()
