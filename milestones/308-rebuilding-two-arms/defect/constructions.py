"""Construct and verify eighteen edge optima with specified component counts in Q9."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def components(selected):
    remaining = set(selected)
    neighbours = {v: sorted(w for j in range(9) if (w := v ^ (1 << j)) in selected) for v in selected}
    assert all(len(a) <= 2 for a in neighbours.values())
    paths = []
    for v in sorted(selected):
        if v not in remaining or len(neighbours[v]) == 2:
            continue
        path, previous, current = [], None, v
        while current is not None:
            assert current in remaining
            remaining.remove(current)
            path.append(current)
            after = [w for w in neighbours[current] if w != previous]
            previous, current = current, after[0] if after else None
        paths.append(path)
    assert not remaining
    assert sum(len(p)-1 for p in paths) == sum(map(len,neighbours.values()))//2
    return paths


def main():
    data = json.loads((HERE.parent/"theory/direct_faces.json").read_bytes())
    rows = []
    for class_size in (960,480,80,2):
        rep = next(r for r in data["orbits_of_16"] if r["orbit"] == class_size)["mask"]
        full = {v for v in range(512) if ((rep >> (v & 31) & 1) ^ ((v >> 5).bit_count() & 1)) == 1}
        base = components(full)
        assert len(full) == 256
        isolated = [p[0] for p in base if len(p)==1]
        internal = [p[1] for p in base if len(p)>=3]
        for delta in range(-2,1 if class_size==2 else 3):
            deleted = isolated[:-delta] if delta<0 else internal[:delta]
            paths = components(full-set(deleted))
            edges = sum(len(p)-1 for p in paths)
            k = len(paths)
            assert k == len(base)+delta
            expected = 256-k-abs(delta)
            assert edges == expected
            rows.append(dict(components=k,edges=edges,vertices=sum(map(len,paths)),five_cube_mask=rep,
                             deleted_vertices=deleted,paths=paths))
    rows.sort(key=lambda row:row["components"])
    assert len({row["components"] for row in rows})==18
    (HERE/"q9-constructions.json").write_text(json.dumps(rows,separators=(",",":"))+"\n",encoding="ascii")
    print([(row["components"],row["edges"]) for row in rows])


if __name__=="__main__":
    main()
