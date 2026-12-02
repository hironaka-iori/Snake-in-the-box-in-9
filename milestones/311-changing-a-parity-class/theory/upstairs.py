"""Check the stored 122-vertex facets directly and count forced dead ends."""
import collections
import gzip
import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def main():
    source = HERE / "balanced-806-807-3-3.txt.gz"
    adjacency = [{v ^ (1 << i) for i in range(8)} for v in range(256)]
    masks = set()
    histogram = collections.Counter()
    orders = collections.Counter()
    example = None
    for line in gzip.open(source, "rt"):
        pair, kind, *parts = map(int, line.split())
        mask = sum(x << (64 * i) for i, x in enumerate(parts))
        assert pair == 806 and kind == 3 and mask not in masks
        masks.add(mask)
        sites = {v for v in range(256) if mask >> v & 1}
        assert len(sites) == 122 and sum(v < 128 for v in sites) == 61
        lower = {v: adjacency[v] & sites for v in sites}
        assert all(len(row) <= 2 for row in lower.values())
        todo = sites.copy()
        lengths = []
        while todo:
            component = {todo.pop()}
            fringe = list(component)
            while fringe:
                for w in lower[fringe.pop()] & todo:
                    todo.remove(w)
                    component.add(w)
                    fringe.append(w)
            assert sum(len(lower[v]) for v in component) == 2 * (len(component) - 1)
            lengths.append(len(component))
        orders[tuple(sorted(lengths))] += 1
        assert lengths.count(1) == 2
        forced = {v for v in sites if len(lower[v]) < 2}
        possible = {v for v in range(256) if v not in sites and len(adjacency[v] & forced) <= 2}
        dead = {v for v in forced if not (adjacency[v] & (forced | possible))}
        assert dead
        histogram[len(dead)] += 1
        if example is None:
            example = dict(mask=str(mask), forced=sorted(forced), dead=sorted(dead))
    assert len(masks) == 1152
    result = dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                  masks=len(masks), obstructed_upper_rows=dict(sorted(histogram.items())),
                  lower_component_sizes=[dict(sizes=s,count=k) for s,k in sorted(orders.items())],
                  first_mask=example)
    (HERE / "upstairs.json").write_text(json.dumps(result, indent=2) + "\n")
    print(len(masks), sorted(histogram.items()), len(orders))


if __name__ == "__main__":
    main()
