"""Match the reachable occupations to earlier facet decisions and archive witnesses."""
from collections import defaultdict
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROUND = HERE.parent
M = ROUND.parent
G = runpy.run_path(str(ROUND / "audit/classes.py"))
family = runpy.run_path(str(ROUND / "closure/membership.py"))["family"]


def read(path):
    return json.loads(path.read_bytes())


def profile(sites):
    return tuple(sorted(map(len, G["components"](sites)), reverse=True))


def native_key(sites):
    return G["canon"](sites, ())[0][0]


def in_standard_facet(path, axis, side):
    below = (1 << axis) - 1
    return [(v & below) | ((v >> (axis + 1)) << axis) | ((((v >> axis) & 1) ^ side) << 8)
            for v in path]


def all_pairs(path):
    assert len(path) == len(set(path)) == 192
    for j, v in enumerate(path):
        assert 0 <= v < 512
        for i, w in enumerate(path[:j]):
            assert ((v ^ w).bit_count() == 1) == (i + 1 == j)
    return len(path) * (len(path) - 1) // 2


def archive_matches(states, by_native, shapes):
    book = read(M.parent / "work/bank9.json")
    prior = M / "297-bridge-48"
    classes = read(prior / "faces-archive.json")
    checked = read(prior / "face-archive-audit.json")["decisions"]
    transferred = read(prior / "face-transfers-audit.json")["classes"]
    lines = {line.split()[0]: line for line in (HERE / "contributor-faces.txt").read_text().splitlines()}
    used = set()
    results = defaultdict(list)
    for cid, group in enumerate(classes):
        tag, axis, side = group[0]
        first = in_standard_facet(book[int(tag[4:])]["vertex_sequence"], axis, side)
        support = {x for x in first if x < 256}
        if profile(support) not in shapes:
            continue
        key = by_native.get(native_key(support))
        if key is None:
            continue
        assert checked.get(f"{cid}-192", {}).get("status") != "excluded" and str(cid) not in transferred
        for tag, axis, side in group:
            record = int(tag[4:])
            raw = in_standard_facet(book[record]["vertex_sequence"], axis, side)
            near = {v for v in raw if v < 256}
            pins = near & {v - 256 for v in raw if v >= 256}
            actual = states[key]
            frames = G["meetings"](near, pins, actual["native"])
            assert len(frames) == 1
            frame = frames[0]
            perm = [1 << j for j in frame["axis_images"]]
            path = [G["transform"](v & 255, perm, frame["translation"]) | (v & 256) for v in raw]
            assert {v for v in path if v < 256} == actual["native"]
            tag = f"{record}:{axis}:{side}"
            assert " UNSAT " in lines[tag]
            used.add(tag)
            results[key].append(dict(record=record, axis=axis, side=side, round297_class=cid,
                map_after_axis_removal=frame, missing_return_mirrors=sorted(actual["ports"]-set(frame["required_ports"])),
                pairs_checked=all_pairs(path), ordered_vertices=path))
    assert used == set(lines)
    return dict(results)


def previous_decisions(states, shapes, by_native):
    r328 = M / "328-rebuilding-a-near-record-double-return"
    ledgers = {
        "328_exact_native_and_return_mirrors": r328 / "decisions-32810.json",
        "328_three_native_intervals_contained": r328 / "decisions-32816.json",
        "329_one_step": ROUND / "decisions-32910.json",
    }
    out = {}
    for kind, ledger in ledgers.items():
        matches = {}
        for d in read(ledger):
            assert d["status"] == "excluded" and not d["pins"]
            positive = set(d["required"])
            near = {v for v in positive if v < 256}
            ports = {v-256 for v in positive if v >= 256}
            if d["banned"]:
                assert set(d["banned"]) == set(range(256))-near
                k = by_native.get(native_key(near))
                candidates = (k,) if k is not None else ()
            else:
                candidates = states
            for k in candidates:
                target = states[k]
                for frame in G["meetings"](near, ports, target["native"]):
                    if set(frame["required_ports"]) <= target["ports"]:
                        matches[k] = d["minimum"]
        out[kind] = matches
    generated = read(M / "298-facet-reconstruction/join/descent.json")["new_classes"]
    fits = [i for i, r in enumerate(generated) if profile(set(r["points"])) in shapes
            and native_key(set(r["points"])) in by_native]
    assert not fits
    out["298_descent_264_matches"] = fits
    return out


def main():
    states = {f"{label}/{r['id']}": r for label in ("near190-any","records-any") for r in family(label)}
    by_native = {native_key(r["native"]): k for k,r in states.items()}
    assert len(by_native) == len(states) == 1549
    shapes = {profile(r["native"]) for r in states.values()}
    archive = archive_matches(states, by_native, shapes)
    earlier = previous_decisions(states, shapes, by_native)
    by_facet = {}
    max_parity = {}
    for label in ("near190-any", "records-any"):
        cores = [r["native"] | {v+256 for v in r["ports"]} for k,r in states.items() if k.startswith(label+"/")]
        by_facet[label] = max(sum((v>>axis)&1 == side for v in s)
                              for s in cores for axis in range(8) for side in (0,1))
        max_parity[label] = max(sum(v.bit_count()%2 == side for v in s) for s in cores for side in (0,1))
    result = dict(distinct_native_supports=len(by_native), archive_classes_compared=1138,
                  archive_matches=archive, earlier=earlier, compulsory_sites_max_on_other_facets=by_facet,
                  compulsory_sites_max_on_one_parity=max_parity)
    (HERE/"transfers.json").write_text(json.dumps(result, separators=(",",":"))+"\n",encoding="ascii")
    print({k:len(v) for k,v in archive.items()}, earlier, by_facet, max_parity)


if __name__ == "__main__":
    main()
