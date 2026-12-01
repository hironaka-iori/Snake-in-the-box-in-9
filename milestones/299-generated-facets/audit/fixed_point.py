"""Verify both inclusions and the first generation of every reachable snake and facet."""
import csv
import io
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from zipfile import ZipFile

from catalogue import HERE, PREV, ROUND, check_path, digest, isometry, permute, profiles, projected, read, save

def local_module(name):
    spec = spec_from_file_location("fixed_point_" + name, HERE / (name + ".py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


closure = local_module("closure")
census = closure.census


def shape_id(q):
    return sha256(census.normal(q).encode("ascii")).hexdigest()


def inventory(points):
    literals = {bytes(sorted(p)): i for i, p in enumerate(points)}
    assert len(literals) == len(points)
    buckets = defaultdict(list)

    @lru_cache(maxsize=128)
    def reference(i):
        sites = frozenset(points[i])
        return sites, profiles(sites, 8)

    def signature(p):
        # Collisions only enlarge the list of candidates for exact isometry.
        return sha256(b"".join(sorted(bytes(v) for v in p.values()))).digest()

    for i, p in enumerate(points):
        assert p and len(set(p)) == len(p)
        sites, rows = reference(i)
        bucket = buckets[signature(rows)]
        for j in bucket:
            other, other_rows = reference(j)
            assert isometry(sites, other, 8, rows, other_rows) is None, ("equivalent facets", i, j)
        bucket.append(i)

    cache = {}
    def identify(sites):
        key = bytes(sorted(sites))
        if key in literals:
            return literals[key], 0, tuple(range(8))
        if key in cache:
            return cache[key]
        rows = profiles(sites, 8)
        for j in buckets[signature(rows)]:
            target, target_rows = reference(j)
            match = isometry(sites, target, 8, rows, target_rows)
            if match is not None:
                shift, axes = match
                assert {permute(v, axes) ^ shift for v in sites} == target
                result = j, shift, tuple(axes)
                cache[key] = result
                return result
        raise ValueError(("unrepresented occupied facet", sorted(sites)))
    return identify


def main():
    points, level, files = closure.snapshot(7)
    assert level == 7
    census_file = HERE / "closure-census-7.json"
    native = read(census_file)
    assert native["source_files_sha256"] == files
    assert native["sha256"] == {"facets": closure.fingerprint(points), "native": digest(census.NATIVE)}
    summary = native["summary"]
    assert (summary["first"], summary["last_exclusive"], summary["threshold"]) == (0, len(points), 189)
    native_shapes = {shape_id(r["path"]): r for r in native.pop("witnesses")}
    assert sum(r["count"] for r in native_shapes.values()) == summary["solutions"]

    original = PREV / "join_audit" / "extended-corpus-audit.json"
    first_census = HERE / "parents-189.json"
    first_facets = HERE / "catalogue.json"
    old, first, verified = read(original), read(first_census), read(first_facets)
    assert old["corpus_sha256"] == verified["original_sha256"] == first["sha256"]["original"] == files["extended.json"]
    assert verified["new_sha256"] == files["new.json"] and first["complete_primary_comparison"]
    start, gen1 = old["distinct"], verified["new_classes"]
    birth = [0] * start + [1] * gen1
    seen, per_stage, claimed_refs = {}, [], []
    counts = [first["summary"][k] for k in ("matched_footprints", "exact_contacts", "solutions")]
    root = ROUND.parents[1]
    with ZipFile(root / "work/record_snakes.csv.zip") as bank:
        csv_data = bank.read("snakes_dim9_190.csv")
    bank191 = root / "work/bank9.json"
    assert sha256(csv_data).hexdigest() == old["bank190_csv_sha256"] and digest(bank191) == old["bank191_sha256"]
    roots = [[list(map(int, row["vertices"].split())), ["snakes_dim9_190.csv", i]]
             for i, row in enumerate(csv.DictReader(io.StringIO(csv_data.decode())))]
    roots.extend([row["vertex_sequence"], ["bank9.json", i]] for i, row in enumerate(read(bank191)))
    for q, source in roots:
        check_path(q)
        key = shape_id(q)
        assert key not in seen
        seen[key] = (0, source, q)
    assert len(seen) == old["donors"]
    del roots
    per_stage.append([0, len(seen), start])

    parents, parent_files = local_module("parents").recorded()
    assert parent_files == first["primary_files_sha256"]
    assert {sha256(w.encode("ascii")).hexdigest() for w in parents} == {r["shape_sha256"] for r in first["classes"]}
    for word, (name, n, q) in parents.items():
        key = shape_id(q)
        assert key not in seen and word == census.normal(q)
        seen[key] = (1, [name, n], q)
    assert len(parents) == verified["distinct_parent_shapes"]
    per_stage.append([1, len(parents), gen1])
    del parents

    prior = start
    for stage in range(2, level + 1):
        if stage == 2:
            record_file = ROUND / "g2-joins-189-0-12918-100000.json"
            data = read(record_file)
            facets = read(ROUND / "generation2.json")[gen1:]
            assert data["start"] == 0 and data["end"] == len(birth) and data["target"] == 189
        else:
            record_file = ROUND / "generations" / f"level-{stage}.json"
            data = read(record_file)
            facets = data["facets"]
            assert data["inputs"] == len(birth)
        assert data["complete"] and data["first_new"] == prior
        for i in range(3):
            counts[i] += data["counts"][-1][i + 3]
        keys = []
        for i, row in enumerate(data["paths"]):
            a, b = row["first"], row["second"]
            assert 0 <= min(a, b) and prior <= max(a, b) < len(birth)
            axes, shift, q = row["axes"], row["shift"], row["path"]
            assert sorted(axes) == list(range(8)) and 0 <= shift < 256 and len(q) >= 190
            assert set(q) == {permute(v, axes) ^ shift for v in points[a]} | {256 + v for v in points[b]}
            check_path(q)
            key = shape_id(q)
            assert key not in seen
            seen[key] = (stage, [record_file.name, i], q)
            keys.append(key)
        prior = len(birth)
        for f in facets:
            source = f["source"]
            if stage == 2:
                assert source[0] == record_file.name
                source = source[1:]
            i, a, s = source
            assert 0 <= i < len(keys) and 0 <= a < 9 and s in (0, 1)
            j = len(birth)
            assert points[j] == bytes(f["points"])
            claimed_refs.append((j, keys[i], a, s))
            birth.append(stage)
        per_stage.append([stage, len(keys), len(facets)])
    assert len(birth) == len(points) and set(seen) == set(native_shapes)
    assert counts == [summary[k] for k in ("matched_footprints", "exact_contacts", "solutions")]
    print("Catalogue, source placements and two independent crossing counts agree.", flush=True)

    identify = inventory(points)
    incidence, first_occurrence = {}, [level + 1] * len(points)
    for key, (stage, source, q) in seen.items():
        independent = native_shapes[key]
        # Equality of SHA identifiers is never accepted as proof of equivalence.
        mapping = census.identifying_map(q, independent["path"])
        ids = [identify(projected(q, a, s))[0] for a in range(9) for s in (0, 1)]
        if stage:
            assert stage == 1 + min(max(birth[i], birth[j]) for i, j in zip(ids[::2], ids[1::2])), key
        for i in ids:
            first_occurrence[i] = min(first_occurrence[i], stage)
        incidence[key] = [stage, source, mapping, ids]
    assert first_occurrence == birth
    source_maps = []
    for j, key, a, s in claimed_refs:
        assert incidence[key][3][2*a+s] == j
        index, shift, axes = identify(projected(seen[key][2], a, s))
        assert index == j
        source_maps.append([j, shift, axes])

    outcome = Counter(len(row["path"]) - 1 for row in native_shapes.values())
    result = dict(vertices_per_cube=512, minimum_edges=189, levels=per_stage,
                  path_classes_by_edges=dict(sorted(outcome.items())), distinct_paths=len(seen),
                  distinct_facets=len(points), labelled_facets=18*len(seen),
                  crossing_counts=dict(zip(("matched_footprints", "exact_contacts", "solutions"), counts)),
                  audit_sha256={p.name:digest(p) for p in (census_file, original, first_census, first_facets)},
                  source_files_sha256=files, generation2_joins_sha256=digest(ROUND/"g2-joins-189-0-12918-100000.json"),
                  path_sources_and_facets=incidence, later_source_maps=source_maps)
    save(HERE/"fixed-point.json",result)
    print(per_stage, dict(sorted(outcome.items())), len(points), "facets;", 18*len(seen), "occurrences", flush=True)


if __name__ == "__main__":
    main()
