"""Replay endpoint extensions from the final independent facet census."""
import csv
from collections import Counter, defaultdict
from hashlib import sha256
from io import StringIO
from zipfile import ZipFile

from fixed_point import HERE, PREV, ROUND, check_path, closure, digest, local_module, read, save

grow = local_module("extension_replay")


def main():
    facets, level, sources = closure.snapshot(7)
    parents = HERE / "closure-census-7.json"
    records = read(parents)
    assert level == records["level"] and sources == records["source_files_sha256"]
    assert records["sha256"]["facets"] == closure.fingerprint(facets)
    assert records["summary"]["first"] == 0 and records["summary"]["last_exclusive"] == len(facets)
    previous_file = HERE / "extension-replay.json"
    previous = {key: top for key, top, _ in read(previous_file)["per_parent"]}

    bank_file = ROUND.parents[1] / "work/bank9.json"
    with ZipFile(bank_file.parent / "record_snakes.csv.zip") as bank:
        csv_data = bank.read("snakes_dim9_190.csv")
    csv_rows = csv.DictReader(StringIO(csv_data.decode()))
    archive = {f"190-{i}": list(map(int, row["vertices"].split())) for i, row in enumerate(csv_rows)}
    archive.update({f"191-{i}": row["vertex_sequence"] for i, row in enumerate(read(bank_file))})
    hashes = read(PREV / "join_audit/extended-corpus-audit.json")
    assert sha256(csv_data).hexdigest() == hashes["bank190_csv_sha256"] and digest(bank_file) == hashes["bank191_sha256"]
    names = {grow.word(q): name for name, q in archive.items()}
    assert len(names) == len(archive) == 1173
    windows = {}
    for name, q in archive.items():
        for start in range(len(q)-189):
            windows.setdefault(grow.word(q[start:start+190]), (name, start))

    maxima = {}
    images = defaultdict(dict)
    occurrences = Counter()
    for i, row in enumerate(records["witnesses"]):
        if len(row["path"]) != 190:
            continue
        key = sha256(row["normal_word"].encode("ascii")).hexdigest()
        assert key not in maxima
        placement = dict(source_side=row["from"], target_side=row["to"], axes=row["axes"],
                         xor=row["xor"], shape_sha256=key)
        q, occupied = grow.reconstruct(placement, facets)
        assert q == row["path"] or q[::-1] == row["path"]
        top = 189
        for left, right in grow.extensions(q, occupied):
            p = list(reversed(left)) + q + list(right)
            length = len(p)-1
            top = max(top, length)
            occurrences[length] += 1
            w = grow.word(p)
            if w in images[length]:
                continue
            check_path(p)
            name = names.get(w)
            witness = dict(parent=key, parent_row=i, left=left, right=right, archive=name)
            if name is None:
                witness["path"] = p
            else:
                witness["archive_to_path"] = grow.mapping(archive[name], p)
            images[length][w] = witness
        if key in previous:
            assert previous[key] == top
        source = windows.get(row["normal_word"])
        assert (top >= 190) == (source is not None)
        if source is not None:
            name, start = source
            grow.mapping(archive[name][start:start+190], q)
        maxima[key] = [i, top, source]

    split = Counter(row[1] for row in maxima.values())
    counts = {n: len(images[n]) for n in (190,191,192)}
    assert len(previous) == 912 and previous.keys() <= maxima.keys() and len(maxima) == 2616
    assert split == {189:1434,190:832,191:350} and counts == {190:807,191:131,192:0}
    assert all(r["archive"] for group in images.values() for r in group.values())
    assert {r["archive"] for r in images[191].values()} == {n for n in archive if n.startswith("191-")}
    primary_file = ROUND / "closure-extensions.json"
    primary = read(primary_file)
    assert split == {int(n): value for n, value in primary["maximum_through_192"].items()}
    assert list(counts.values()) == primary["distinct_at_190_191_192"]
    assert len(maxima) == primary["parents"] and len(windows) == primary["archived_windows"]
    assert split[189] == primary["parents_outside_archive"] and len(maxima)-split[189] == primary["parents_inside_archive"]
    result = dict(census_sha256=digest(parents), facets_sha256=records["sha256"]["facets"],
                  previous_912_sha256=digest(previous_file),primary_sha256=digest(primary_file),
                  bank190_csv_sha256=hashes["bank190_csv_sha256"],bank191_sha256=hashes["bank191_sha256"],
                  parents=len(maxima),parent_maxima=dict(split),labelled_extensions=dict(occurrences),
                  distinct_extensions=counts,per_parent=maxima,
                  images=[r for n in (190,191,192) for r in images[n].values()])
    save(HERE / "closed-endpoints.json",result)
    print("parent maxima",dict(sorted(split.items())),"distinct extensions",counts,
          "labelled",dict(sorted(occurrences.items())),flush=True)


if __name__ == "__main__":
    main()
