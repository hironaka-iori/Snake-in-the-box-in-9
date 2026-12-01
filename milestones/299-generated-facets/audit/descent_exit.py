"""Check the literal descent through 188 edges and its return outside the 189-edge closure."""
from hashlib import sha256

from fixed_point import HERE, ROUND, census, check_path, closure, digest, inventory, permute, projected, read, save


def verify_join(row, facets, length):
    a, b, axes, shift, q = (row[k] for k in ("first", "second", "axes", "shift", "path"))
    assert 0 <= min(a,b) and max(a,b) < len(facets)
    assert len(q)-1 == row["edges"] == length and sorted(axes) == list(range(8)) and 0 <= shift < 256
    check_path(q)
    assert set(q) == {shift ^ permute(v, axes) for v in facets[a]} | {v+256 for v in facets[b]}
    return census.normal(q)


def main():
    points, level, _ = closure.snapshot(7)
    folder = ROUND / "free/descent188"
    parent_file = folder / "parents-0-22526-64.json"
    result_file = folder / "return-189-0-22963-1.json"
    closed_file = HERE / "closure-census-7.json"
    sample, result, closed = read(parent_file), read(result_file), read(closed_file)
    initial = len(points)
    assert level == 7 and initial == result["first_new"] == sample["inputs"]
    stamp = closure.fingerprint(points)
    assert stamp == sample["closed_catalogue_sha256"] == result["closed_catalogue_sha256"] == closed["sha256"]["facets"]
    assert result["input_samples"] == {parent_file.name:digest(parent_file)}
    shapes = {r["normal_word"] for r in closed["witnesses"] if len(r["path"]) == 190}
    assert len(shapes) == 2616

    parents = sample["paths"]
    assert len(parents) == len({verify_join(r, points, 188) for r in parents}) == 64
    new = sample["facets"]
    points += [bytes(f["points"]) for f in new]
    assert len(new) == 437 and len(points) == result["inputs"] and closure.fingerprint(points) == result["expanded_sha256"]
    identify = inventory(points)
    source_maps = []
    for j,f in enumerate(new, initial):
        i, a, side = f["source"]
        assert 0 <= i < len(parents) and 0 <= a < 9 and side in (0,1)
        found, shift, axes = identify(projected(parents[i]["path"],a,side))
        assert found == j
        source_maps.append([j,i,a,side,shift,axes])
    all_facets = [[identify(projected(p["path"],a,s))[0] for a in range(9) for s in (0,1)] for p in parents]
    assert {j for row in all_facets for j in row if j >= initial} == set(range(initial,len(points)))

    witnesses = []
    for i,r in enumerate(result["paths"]):
        word = verify_join(r,points,189)
        assert word not in shapes and max(r["first"],r["second"]) >= initial
        new_sources = [source_maps[j-initial] for j in [r["first"],r["second"]] if j >= initial]
        witnesses.append(dict(row=i,first=r["first"],second=r["second"],new_facet_sources=new_sources,
                              shape_sha256=sha256(word.encode("ascii")).hexdigest()))
    assert len(witnesses) == 1
    save(HERE/"descent-exit.json",dict(parent_sample_sha256=digest(parent_file),return_sha256=digest(result_file),
         closed_census_sha256=digest(closed_file),old_facets=initial,sampled_parents=len(parents),
         new_facets=len(new),outside_189_shapes=witnesses,facet_source_maps=source_maps,parent_facets=all_facets))
    print(len(parents),"source joins,",len(new),"inequivalent new facets,",witnesses,flush=True)


if __name__ == "__main__":
    main()
