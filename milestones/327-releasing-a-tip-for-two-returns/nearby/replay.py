"""Verify the reported maxima using partitions of transition positions."""
from collections import Counter
from itertools import groupby
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
original = runpy.run_path(str(HERE / "scan.py"))


def blocks(vertices):
    """One unordered nonzero position mask for each distinct transition."""
    by_axis = {}
    for i, (a, b) in enumerate(zip(vertices, vertices[1:])):
        step = a ^ b
        by_axis[step] = by_axis.get(step, 0) | (1 << i)
    return tuple(sorted(by_axis.values()))


def subblocks(full, at, length):
    mask = (1 << length) - 1
    return tuple(sorted(z for b in full if (z := (b >> at) & mask)))


def main():
    M = HERE.parents[1]
    paper = json.loads((M / "248-rooted-arm-capacity/parents.json").read_bytes())
    arm, = [r["path"][:90] for r in paper["rows"] if r["donor_index"] == 59]
    report = json.loads((HERE / "matches.json").read_bytes())
    results = {}
    for name, entry in report.items():
        bank = original["more_paths"]() if name == "additional189" else original["donors"](name)[1]
        sets = {"any":set(), "two_short":set()}
        min_components, run_counts = 512, Counter()
        for p in bank:
            for ax in range(9):
                runs = [list(g) for _,g in groupby(p, lambda v: (v >> ax) & 1)]
                for side in (0, 1):
                    native = list(range(side, len(runs), 2))
                    internal = [j for j in native if 0 < j < len(runs)-1]
                    for i in native:
                        rest = [j for j in internal if j != i]
                        if len(rest) < 2:
                            continue
                        n = len(runs[i])-1
                        part = blocks(runs[i])
                        sets["any"].add((n, part))
                        run_counts["any"] += 1
                        if sum(len(runs[j]) == 3 for j in rest) >= 2:
                            sets["two_short"].add((n, part))
                            min_components = min(min_components, len(native))
                            run_counts["two_short"] += 1
        assert dict(run_counts) == entry["marked_run_counts"]
        assert min_components == min(map(int, entry["native_component_counts_with_two_short"]))
        for kind, runs in sets.items():
            assert max(n for n, _ in runs) == entry["unconstrained_donor_longest_runs"][kind]["edges"]
        comparison = {}
        for key, row in entry["maxima"].items():
            k = row["edges"] + 1
            starts = (0,) if key.startswith("initial") else range(len(arm)-k)
            forbidden = set()
            for i in starts:
                piece = arm[i:i+k+1]
                forbidden.update((blocks(piece), blocks(piece[::-1])))
            family = "two_short" if "short" in key else "any"
            intervals = 0
            for n, p in sets[family]:
                for i in range(n-k+1):
                    assert subblocks(p, i, k) not in forbidden
                    intervals += 1
            p = row["ordered_vertices"]
            i, j = row["path_offset"], row["donor_offset"]
            assert p[i:i+k] == arm[j:j+k]
            assert len(set(p)) == len(p) and all(0 <= v < 512 for v in p)
            assert all(((x ^ p[b]).bit_count() == 1) == (b == a+1)
                       for a, x in enumerate(p) for b in range(a+1, len(p)))
            planes = [list(g) for _, g in groupby(p, lambda v: v >> 8)]
            assert [len(q)-1 for q in planes] == row["facet_run_edges"]
            marked = row["marked_run"]
            assert sum(len(q) for q in planes[:marked]) <= i
            assert i+k <= sum(len(q) for q in planes[:marked+1])
            assert planes[marked][0] < 256
            returns = [q for h,q in enumerate(planes) if h != marked and 0 < h < len(planes)-1 and q[0] < 256]
            assert len(returns) >= 2 and (family == "any" or sum(len(q)==3 for q in returns) >= 2)
            comparison[key] = dict(first_excluded_length=k, distinct_run_windows_checked=intervals,
                                   witness_unordered_pairs=len(p)*(len(p)-1)//2)
        results[name] = dict(distinct_transition_partitions={x:len(y) for x,y in sets.items()},
                             minimum_native_components_with_two_short=min_components,
                             comparisons=comparison)
        print(name, min_components, flush=True)
    (HERE / "replay.json").write_text(json.dumps(results, indent=2)+"\n", encoding="ascii")


if __name__ == "__main__":
    main()
