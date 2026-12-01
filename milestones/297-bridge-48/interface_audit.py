"""Verify each labelled boundary map directly from the ordered donor path."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, groupby
import json
from pathlib import Path

from patch_audit import bank

HERE = Path(__file__).resolve().parent


@lru_cache(maxsize=None)
def projection(d, axes):
    free = [i for i in range(d) if i not in axes]
    return [sum(((v >> a) & 1) << k for k, a in enumerate(free)) for v in range(1 << d)]


def verify(group, codimension):
    donors = bank(group)
    file = HERE / f"interfaces-{group}-c{codimension}.json"
    raw = file.read_bytes()
    data = json.loads(raw)
    classes = [(int(row["forbidden"]), tuple(map(tuple, row["ports"]))) for row in data["classes"]]
    assert len(classes) == len(set(classes))
    expected = {(name, axes, layer) for name,(d,_) in donors.items()
                for axes in combinations(range(d), codimension) for layer in range(1 << codimension)}
    counts = Counter()
    outside_sizes = {}
    for name, axes, layer, cls, fixed, origin, perm in data["instances"]:
        axes = tuple(axes)
        expected.remove((name, axes, layer))
        d, p = donors[name]
        assert 0 <= cls < len(classes) and sorted(perm) == list(range(d-codimension))
        assert 0 <= origin < 1 << (d-codimension)
        mask = sum(1 << a for a in axes)
        assignment = sum(((layer >> k) & 1) << a for k,a in enumerate(axes))
        proj = projection(d, axes)
        # In an induced donor an outside component is a maximal outside run.
        # Compute every actual neighbour in the mutable face from its fixed bits.
        forbidden = set()
        components = []
        exterior = 0
        for outside, run in groupby(p, key=lambda v: (v & mask) != assignment):
            seq = list(run)
            if not outside:
                continue
            exterior += len(seq)
            contacts = []
            for idx, v in enumerate(seq):
                difference = (v & mask) ^ assignment
                if difference.bit_count() != 1:
                    continue
                u = v ^ difference
                assert (u & mask) == assignment and (v ^ u).bit_count() == 1
                moved = proj[u] ^ origin
                label = sum(((moved >> a) & 1) << j for j,a in enumerate(perm))
                if 0 < idx < len(seq)-1:
                    forbidden.add(label)
                else:
                    contacts.append(label)
            components.append(contacts)
        assert exterior == fixed
        ports = tuple(sorted(tuple(sorted(x for x in port if x not in forbidden)) for port in components))
        assert (sum(1 << x for x in forbidden), ports) == classes[cls]
        counts[cls] += 1
        outside_sizes.setdefault(cls, set()).add(fixed)
    assert not expected and set(counts) == set(range(len(classes)))
    return dict(catalogue_sha256=sha256(raw).hexdigest(), donors=len(donors), codimension=codimension,
                labelled_faces=sum(counts.values()), represented_classes=len(classes),
                largest_class=max(counts.values()), classes_with_varying_outside_size=sum(
                    len(s)>1 for s in outside_sizes.values()), all_declared_maps_verified=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("group", choices=("archive","controls"))
    parser.add_argument("--codim", type=int, default=2)
    args = parser.parse_args()
    result = verify(args.group, args.codim)
    dest = HERE/f"interfaces-{args.group}-c{args.codim}-audit.json"
    tmp = dest.with_suffix(".pending")
    tmp.write_text(json.dumps(result,indent=2)+"\n", encoding="utf8")
    tmp.replace(dest)
    print(json.dumps(result))
