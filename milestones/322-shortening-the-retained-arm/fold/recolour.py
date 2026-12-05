"""Enumerate all lifts of every folded projection of an archived snake."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "319-regrowing-reconstructed-arms"))
from regrow import key, source
from folded_lift import check_path


def free_components(path, mask, contacts):
    parents = list(range(len(path)))

    def root(index):
        while index != parents[index]:
            parents[index] = parents[parents[index]]
            index = parents[index]
        return index

    for i, v in enumerate(path):
        if i and not ((path[i-1] ^ v) & mask):
            parents[root(i)] = root(i-1)
        for j in contacts[v ^ mask]:
            if j > i + 1:
                parents[root(j)] = root(i)

    groups = {}
    for i in range(len(path)):
        groups.setdefault(root(i), []).append(i)
    fixed = set()
    free = []
    for group in groups.values():
        parity = (path[group[0]] & mask).bit_count() % 2
        if parity in fixed:
            free.append(group)
        else:
            fixed.add(parity)
    return len(groups), free


def main(bank):
    count = {"records": 131, "near190": 1042, "eight96": 11}[bank]
    dim, _, paths = source(bank, 0, count)
    archive = {key(p): i for i, p in enumerate(paths)}
    known = dict(archive)
    histogram = Counter()
    adjustments = shapes_outside = 0
    rows, outside = [], []
    exemplar = None
    for donor, path in enumerate(paths):
        check_path(path, dim)
        contacts = [[] for _ in range(1 << dim)]
        for i, v in enumerate(path):
            contacts[v].append(i)
            for axis in range(dim):
                contacts[v ^ (1 << axis)].append(i)
        destinations = {donor}
        donor_histogram = Counter()
        for a, b in combinations(range(dim), 2):
            mask = (1 << a) | (1 << b)
            components, free = free_components(path, mask, contacts)
            donor_histogram[components] += 1
            histogram[components] += 1
            for choice in range(1, 1 << len(free)):
                q = path[:]
                flips = [i for group, indices in enumerate(free)
                         if choice & (1 << group) for i in indices]
                for i in flips:
                    q[i] ^= mask
                check_path(q, dim)
                shape = key(q)
                if shape not in known:
                    known[shape] = len(known)
                    shapes_outside += 1
                    outside.append(dict(id=known[shape], donor=donor, axes=[a,b],
                                        changed_positions=sorted(flips), vertices=q))
                dest = known[shape]
                destinations.add(dest)
                adjustments += 1
                if exemplar is None or (donor == 895 and exemplar["donor"] != 895):
                    exemplar = dict(donor=donor, axes=[a,b], destination=dest,
                                    changed_positions=sorted(flips), vertices=q)
        rows.append(dict(donor=donor, components=dict(sorted(donor_histogram.items())),
                         destinations=sorted(destinations)))
    payload = dict(bank=bank, dimension=dim, donors=len(paths),
                   input_sha256=sha256(bytes().join(bytes(key(p)) for p in paths)).hexdigest(),
                   placements=sum(histogram.values()), components=dict(sorted(histogram.items())),
                   additional_representatives=adjustments, outside_shapes=shapes_outside,
                   nontrivial_example=exemplar, outside=outside, rows=rows)
    (HERE / (bank+"-recolour.json")).write_text(
        json.dumps(payload,separators=(",", ":"))+"\n", encoding="utf-8",newline="\n")
    print(bank, "placements", payload["placements"], "components", sorted(histogram.items()),
          "additional representatives", adjustments, "outside shapes", shapes_outside)


if __name__ == "__main__":
    main(sys.argv[1])
