"""Check explicit paths against complete labelled masks and both donor archives."""
from collections import defaultdict
from csv import DictReader
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "295-short-connectors"
ROOT = HERE.parent.parent


def read(path):
    return json.loads(path.read_bytes())


def shape(path):
    axes = [u ^ v for u, v in zip(path, path[1:])]
    assert all(delta in {1 << i for i in range(9)} for delta in set(axes))
    def normal(steps):
        labels = {}
        return bytes(labels.setdefault(axis, len(labels)) for axis in steps)
    return min(normal(axes), normal(reversed(axes)))


def archive():
    result = defaultdict(list)
    with ZipFile(ROOT / "work/record_snakes.csv.zip") as bundle:
        raw = bundle.read("snakes_dim9_190.csv")
    expected = read(HERE.parent / "244-190-path-construction/results.json")["member_sha256"]
    assert sha256(raw).hexdigest() == expected
    records = list(DictReader(StringIO(raw.decode("utf8"))))
    assert len(records) == 1042
    for i, row in enumerate(records):
        path = list(map(int, row["vertices"].split()))
        assert len(path) == 191
        result[shape(path)].append(f"190-{i}")
    records = read(ROOT / "work/bank9.json")
    assert len(records) == 131
    for i, row in enumerate(records):
        path = row["vertex_sequence"]
        assert len(path) == 192
        result[shape(path)].append(f"191-{i}")
    return result


def latest(path):
    return {r["id"]: r for r in map(json.loads, path.read_bytes().splitlines())}


def masks(snapshot=None):
    # Each entry lists the two required extensions in the order used by the full path.
    by_bridge = defaultdict(lambda: defaultdict(set))
    newer = {key for key, r in latest(HERE / "prefix-191.jsonl").items() if r["status"] == "excluded"}
    if snapshot is not None:
        assert set(snapshot) <= newer
        newer = set(snapshot)
    for size in (8, 16, 32, 56):
        decisions = latest(PREVIOUS / f"prefix{size}-at191.jsonl")
        for key, item in read(PREVIOUS / f"prefix{size}.json").items():
            previous = decisions[key]["status"] in ("excluded", "capacity")
            if not previous and (size != 8 or key not in newer):
                continue
            source = f"round295_{size}" if previous else "round296_8"
            for example in item["examples"]:
                tail = tuple(example["tail"])
                assert len(tail) == size and example["side"] in ("left", "right")
                pair = (tail[::-1], ()) if example["side"] == "left" else ((), tail)
                by_bridge[example["bridge"]][source].add(pair)
    for file in sorted(HERE.glob("patterns[0-9]*.json")):
        data = read(file)
        for bridge, records in data["bridges"].items():
            for row in records["minimal"]:
                by_bridge[int(bridge)][file.stem].add((tuple(row["left"]), tuple(row["right"])))
    return by_bridge


def check_path(path):
    positions = {v: i for i, v in enumerate(path)}
    assert len(positions) == len(path) and all(0 <= v < 512 for v in path)
    for i, v in enumerate(path):
        adjacent = {positions[v ^ (1 << d)] for d in range(9) if v ^ (1 << d) in positions}
        assert adjacent == {j for j in (i-1, i+1) if 0 <= j < len(path)}


def inspect(path, core, exclusions, records, arm_lengths=None):
    check_path(path)
    path = tuple(path)
    core = tuple(core)
    index = path.index(core[0])
    if path[index:index+len(core)] != core:
        path = path[::-1]
        index = path.index(core[0])
    assert path[index:index+len(core)] == core
    end = index + len(core)
    if arm_lengths is not None:
        assert arm_lengths == [index, len(path)-end]
    vertices = set(path)
    hits = {}
    for source, pairs in exclusions.items():
        count = 0
        for left, right in pairs:
            contained = all(v in vertices for v in left + right)
            adjacent = len(left) <= index and path[index-len(left):index] == left and path[end:end+len(right)] == right
            assert adjacent == contained
            count += contained
        threshold = int(source[8:]) if source.startswith("patterns") else 191
        assert len(path)-1 < threshold or count == 0
        hits[source] = count
    matches = records.get(shape(path), []) if len(path) in (191, 192) else None
    return dict(edges=len(path)-1, arm_lengths=[index, len(path)-end], archive_matches=matches,
                contained_masks=hits)


def moved_origins(cores):
    seeds = [("190-donor", 48, read(PREVIOUS / "arms-mixed-best.json")["by_start"]["88"]["path"])]
    for r in latest(PREVIOUS / "repair.jsonl").values():
        if r.get("length") == 185 and r["status"] == "witness":
            seeds.append(("185-"+r["id"], 305, r["path"]))
    for b in cores:
        seeds.append((f"splice-{b}", b, read(HERE / "splice-arm.json")["bridges"][str(b)]["best"]["path"]))
        for kind, w in read(HERE / "rebuild-gaps.json")["bridges"][str(b)]["best"].items():
            seeds.append((f"gap-{b}-{kind}", b, w["path"]))
    result = {}
    for name, b, p in seeds:
        core = cores[b]
        for path in (p, p[::-1]):
            i = path.index(core[0])
            if path[i:i+len(core)] == core:
                result[name] = (path[:i+1][::-1], path[i+len(core)-1:])
                break
    return result


def check_moved(arm, desc, origins):
    arms = origins[desc["donor"]]
    if desc["kind"] == "original":
        assert len(arm) == desc["vertices"] and arm == arms[desc["side"]][:len(arm)]
        return
    assert desc["kind"] == "moved"
    s, t = desc["section"]
    original = arms[desc["origin"]][s:t]
    mapped = original[:]
    swap = desc["coordinates"]
    if swap is not None:
        i, j = swap
        assert 0 <= i < j < 9
        mask = (1 << i) | (1 << j)
        mapped = [v ^ mask if (v & mask).bit_count() == 1 else v for v in mapped]
    mapped = [v ^ desc["translation"] for v in mapped]
    assert mapped != original
    if desc["reverse"]:
        mapped.reverse()
    trimmed = desc["outer_trim"]
    assert 0 <= trimmed < len(mapped) and 0 <= desc["connector_edges"] < len(arm)
    assert arm[desc["connector_edges"]:] == mapped[:len(mapped)-trimmed]


def main():
    cases = read(PREVIOUS / "connectors.json")["classes"]
    cores = {o["interior"][0]: c["path"] for c in cases.values() for o in c["occurrences"]
             if o["pair"] == "88-forward-reverse" and len(o["interior"]) == 1}
    assert cores.keys() == {48, 305}
    exclusions = masks()
    records = archive()
    result = {}
    for file in sorted(HERE.glob("regrow*.json")):
        entries = {}
        for label, row in read(file)["bridges"].items():
            b = int(label)
            for kind in ("best", "best_escaped"):
                w = row[kind]
                if w is None:
                    entries[f"{label}-{kind}"] = None
                    continue
                info = inspect(w["path"], cores[b], exclusions[b], records, w["arm_lengths"])
                assert info["edges"] == w["edges"]
                if kind == "best_escaped":
                    assert not any(info["contained_masks"].get(key, 0) for key in ("round295_8", "round295_16"))
                entries[f"{label}-{kind}"] = info
        result[file.name] = entries
    for file in sorted(HERE.glob("splice-*.json")):
        data = read(file)
        if "certified_prefixes" not in data or "bridges" not in data:
            continue
        snapshot = masks(data["certified_prefixes"])
        entries = {}
        for label, row in data["bridges"].items():
            b = int(label)
            for kind in ("initial", "best"):
                witness = row[kind]
                info = inspect(witness["path"], cores[b], exclusions[b], records, witness["arm_lengths"])
                at_run = inspect(witness["path"], cores[b], snapshot[b], records)["contained_masks"]
                assert info["edges"] == witness["edges"]
                assert not any(at_run.get(s, 0) for s in ("round295_8", "round295_16", "round296_8"))
                entries[f"{label}-{kind}"] = info
        result[file.name] = entries
    for file in sorted(HERE.glob("rebuild-gaps*.json")):
        entries = {}
        for label, row in read(file)["bridges"].items():
            b = int(label)
            terms = {frozenset(left + right) for source, pairs in exclusions[b].items()
                     if source != "patterns192" for left, right in pairs}
            for stage in ("initial", "best"):
                for kind, w in row[stage].items():
                    info = inspect(w["path"], cores[b], exclusions[b], records, w["arm_lengths"])
                    selected = set(w["path"])
                    hits = sum(term <= selected for term in terms)
                    assert info["edges"] == w["edges"] and w["excluded_patterns"] == hits
                    assert kind == "all" or (kind == "escaped" and hits == 0)
                    entries[f"{label}-{stage}-{kind}"] = info
        result[file.name] = entries
    for file in sorted(HERE.glob("rebuild-targeted*.json")):
        entries = {}
        for label, row in read(file)["bridges"].items():
            b = int(label)
            terms = {frozenset(left + right) for pairs in exclusions[b].values() for left, right in pairs}
            minimal = [term for term in terms if not any(other < term for other in terms)]
            assert len(minimal) == row["minimal_masks"]
            for stage in ("initial", "best"):
                for kind, w in row[stage].items():
                    info = inspect(w["path"], cores[b], exclusions[b], records, w["arm_lengths"])
                    selected = set(w["path"])
                    hits = sum(term <= selected for term in minimal)
                    assert info["edges"] == w["edges"] and w["contained_minimal_masks"] == hits
                    assert kind == "all" or (kind == "escaped" and hits == 0)
                    entries[f"{label}-{stage}-{kind}"] = info
        result[file.name] = entries
    for file in sorted(HERE.glob("repair-walk*.json")):
        if file.name == "repair-walk-diagnostic.json":
            continue
        entries = []
        for row in read(file)["jobs"]:
            if row["status"] != "witness":
                continue
            b = row["bridge"]
            info = inspect(row["path"], cores[b], exclusions[b], records, row["arm_lengths"])
            assert row["minimum_defects"] == 0 and info["edges"] == row["edges"] == row["target"]
            entries.append(dict(bridge=b, **info))
        result[file.name] = entries
    for file in sorted(HERE.glob("moved-splice*.json")):
        data = read(file)
        dated = masks(data["certified_prefixes"])
        origins = moved_origins(cores)
        entries = {}
        for label, row in data["bridges"].items():
            b = int(label)
            for kind, w in row["best"].items():
                path = w["path"]
                info = inspect(path, cores[b], dated[b], records, w["arm_lengths"])
                assert info["edges"] == w["edges"] and info["contained_masks"] == w["contained_masks"]
                i, _ = w["arm_lengths"]
                arms = (path[:i+1][::-1], path[i+len(cores[b])-1:])
                for arm, desc in zip(arms, w["origins"], strict=True):
                    check_moved(arm, desc, origins)
                    if kind.startswith("both_moved_"):
                        assert desc["kind"] == "moved"
                for family, n in info["contained_masks"].items():
                    if kind.endswith("escaped192") or (kind.endswith("escaped191") and family != "patterns192"):
                        assert n == 0
                entries[f"{label}-{kind}"] = info
        result[file.name] = entries
    for file in sorted(HERE.glob("*.jsonl")):
        for row in map(json.loads, file.read_bytes().splitlines()):
            if row.get("status") == "witness":
                b = row["bridge"]
                info = inspect(row["path"], cores[b], exclusions[b], records)
                if "prefix_snapshot" in row:
                    snap = masks(row["prefix_snapshot"])[b]
                    used = inspect(row["path"], cores[b], snap, records)["contained_masks"]
                    assert not any(used.get(s, 0) for s in ("round295_8", "round295_16", "round296_8",
                                                            "patterns"+row["tier"]))
                    if row["source"] == "splice":
                        seed = read(HERE / "splice-arm.json")["bridges"][str(b)]["best"]["path"]
                    else:
                        seed = read(HERE / "rebuild-gaps.json")["bridges"][str(b)]["best"][row["source"]]["path"]
                    for q in (seed, seed[::-1]):
                        if cores[b][0] in q:
                            i = q.index(cores[b][0])
                            if q[i:i+len(cores[b])] == cores[b]:
                                break
                    else:
                        raise ValueError("Seed does not contain the assigned core")
                    indices = row["indices"]
                    assert indices == sorted(set(indices)) and set(range(i, i+len(cores[b]))) <= set(indices)
                    assert all(0 <= j < len(q) and q[j] in row["path"] for j in indices)
                    assert info["edges"] == row["target"]
                else:
                    assert info["edges"] == row["length"]
                result.setdefault(file.name, {})[row["id"]] = info
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
