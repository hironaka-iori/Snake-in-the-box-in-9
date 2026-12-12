"""Check selected extension families independently using cube adjacency and MiniCard."""
import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from pysat.solvers import Minicard

from census import archive, digest, mask, shape, solve, validate

NEIGHBOURS = [{x ^ (1 << h) for h in range(9)} for x in range(512)]


def recover(sites, words):
    required = set(sites)
    internal = {v for v in required if len(NEIGHBOURS[v] & required) == 2}
    domain = required | {
        y for y in range(512)
        if len(NEIGHBOURS[y] & required) <= 2 and not (NEIGHBOURS[y] & internal)
    }
    domain = {x for x in domain if NEIGHBOURS[x] & domain}
    assert required <= domain
    edges = {x: NEIGHBOURS[x] & domain for x in domain}
    images = {}
    cuts = 0

    # Use two variables per vertex. Index 1+x marks occupation, and
    # 513+x marks a selected endpoint. A solution can initially contain
    # disjoint induced cycles in addition to its unique open path.
    with Minicard() as s:
        for x in required:
            s.add_clause([x + 1])
        for x in sorted(domain):
            neighbours = [v + 1 for v in sorted(edges[x])]
            selected, endpoint = 1 + x, 513 + x
            s.add_clause([-endpoint, selected])
            s.add_clause([-selected, *neighbours])
            for u in neighbours:
                s.add_clause([-selected, endpoint, *(v for v in neighbours if v != u)])
            for u, v in combinations(neighbours, 2):
                s.add_clause([-endpoint, -u, -v])
            for u, v, w in combinations(neighbours, 3):
                s.add_clause([-selected, -u, -v, -w])
        s.add_atmost([x + 513 for x in sorted(domain)], 2)
        s.add_atmost([-x - 513 for x in sorted(domain)], len(domain) - 2)
        for side in (0, 1):
            colour = sorted(x for x in domain if x.bit_count() % 2 == side)
            omissions = [-x - 1 for x in colour if x not in required]
            s.add_atmost(omissions, len(colour) - 96)
            s.add_atmost(omissions + [x + 513 for x in colour], len(colour) - 95)
        for x in sorted(domain):
            for i, j in combinations(range(9), 2):
                d, e = 1 << i, 1 << j
                if x & (d | e):
                    continue
                square = (x, x | d, x | e, x | d | e)
                if all(y in domain for y in square):
                    s.add_clause([-y - 1 for y in square])

        while s.solve():
            model = set(s.get_model())
            selected = {x for x in domain if x + 1 in model}
            assert required <= selected and len(selected) >= 192
            graph = {x: edges[x] & selected for x in selected}
            assert all(1 <= len(ns) <= 2 for ns in graph.values())
            tips = [x for x in selected if len(graph[x]) == 1]
            assert len(tips) == 2

            def component(start):
                order = [start]
                while candidates := graph[order[-1]] - set(order):
                    order.append(min(candidates))
                return order

            path = component(min(tips))
            leftover = selected - set(path)
            if leftover:
                while leftover:
                    cycle = component(min(leftover))
                    assert cycle[0] in graph[cycle[-1]]
                    s.add_clause([-x - 1 for x in cycle])
                    cuts += 1
                    leftover.difference_update(cycle)
                continue
            validate(path)
            if len(path) > 192 or shape(path) not in words:
                raise RuntimeError(f"New {len(path) - 1}-edge snake found: {path}")
            images[mask(path)] = words[shape(path)]
            # The archive was checked for maximality at both ends.
            s.add_clause([-x - 1 for x in sorted(selected)])
    assert images
    return len(images), digest(sorted(images.items())), cuts


def samples(donors):
    for i, (sites, _) in enumerate(donors):
        # The missing sites are again available, so each case must at least
        # recover its donor. The hash fixes one reproducible selection.
        yield sorted(sorted(sites, key=lambda x: digest([i, x]))[i % 7:])


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    args = parser.parse_args()
    exe = args.solver.resolve(strict=True)
    paths, words, donors = archive()
    receipts = []
    for sites in samples(donors):
        count, fingerprint, _ = recover(sites, words)
        metrics, expected, _ = solve(exe, sites, 0, words, [])
        assert count == metrics[-1] and fingerprint == expected
        receipts.append((sites, count, fingerprint))
    print(json.dumps({
        "cases": len(receipts),
        "required_sizes": dict(sorted(Counter(len(s) for s, _, _ in receipts).items())),
        "labelled_orders": sum(n for _, n, _ in receipts),
        "rows_sha256": digest(receipts),
    }, indent=2))


if __name__ == "__main__":
    main()
