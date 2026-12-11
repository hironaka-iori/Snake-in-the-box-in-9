"""Compare facet runs in the high-length catalogues with the initial arm of donor 59."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import accumulate
from operator import xor
from pathlib import Path
import gzip
import json
import runpy

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
donors = runpy.run_path(str(M / "309-rebuilding-the-missing-face/transplant/scan.py"))["donors"]


def word(path):
    return [a ^ b for a, b in zip(path, path[1:])]


def shape(steps):
    renumber = {}
    return bytes(renumber.setdefault(x, len(renumber)) for x in steps)


def more_paths():
    letters = M / "321-rejoining-a-severed-arm/extended-187-850000-harvest-outside189.txt.gz"
    with gzip.open(letters, "rb") as f:
        for line in f:
            yield list(accumulate((1 << (b - 97) for b in line.strip()), xor, initial=0))
    final = M / "322-shortening-the-retained-arm/fold/all189-regrow-new-words.txt.gz"
    seq = bytes.fromhex(gzip.decompress(final.read_bytes()).decode().strip())
    yield list(accumulate((1 << b for b in seq), xor, initial=0))


def placed(path, at, length, donor, start, axis):
    # Choose the lexicographically first completion on unused horizontal axes.
    delta = {axis: 256}
    delta.update(zip(word(path[at:at+length+1]), word(donor[start:start+length+1])))
    assert len(delta) == len(set(delta.values()))
    axes = {1 << d for d in range(9)}
    delta.update(zip(sorted(axes - delta.keys()), sorted(axes - set(delta.values()))))
    images = [sum(b for a, b in delta.items() if (x ^ path[at]) & a) ^ donor[start] for x in path]
    assert images[at:at+length+1] == donor[start:start+length+1]
    assert len(images) == len(set(images)) and all(0 <= x < 512 for x in images)
    assert all(((x ^ images[j]).bit_count() == 1) == (j == i+1)
               for i, x in enumerate(images) for j in range(i+1, len(images)))
    return images


def scan(bank, donor, width=12):
    # A seed of this length suffices whenever a recorded maximum attains it.
    template = word(donor)
    index = defaultdict(list)
    for start in range(len(template) - width + 1):
        index[shape(template[start:start+width])].append(start)
    best = {}
    winners = {}
    counts = Counter()
    longest_run = {}
    marked_counts = Counter()
    native_counts_short = Counter()
    paths_hash = sha256()
    total = 0
    for row, original in enumerate(bank):
        total += 1
        paths_hash.update(b"".join(v.to_bytes(2, "little") for v in original))
        for rev in (False, True):
            path = original[::-1] if rev else original
            edges = word(path)
            cuts = defaultdict(list)
            for i, a in enumerate(edges):
                cuts[a].append(i)
            signatures = {}
            for axis, positions in cuts.items():
                runs = list(zip([0, *(i+1 for i in positions)], [*positions, len(edges)]))
                for k, (first, last) in enumerate(runs):
                    returns = [j for j in range(1, len(runs)-1) if j != k and j % 2 == k % 2]
                    if len(returns) < 2:
                        continue
                    short = sum(runs[j][1]-runs[j][0] == 2 for j in returns) >= 2
                    if not rev:
                        if short:
                            native_counts_short[len(runs[k%2::2])] += 1
                        for label in (["any", "two_short"] if short else ["any"]):
                            marked_counts[label] += 1
                            if last-first > longest_run.get(label, {}).get("edges", -1):
                                longest_run[label] = dict(edges=last-first, source_index=row,
                                    axis=axis.bit_length()-1, marked_run=k,
                                    facet_run_edges=[b-a for a,b in runs])
                    if short:
                        for at in range(first, last):
                            assigned = {}
                            used = set()
                            n = 0
                            while n < min(len(template), last-at):
                                x, y = edges[at+n], template[n]
                                if x in assigned and assigned[x] != y or x not in assigned and y in used:
                                    break
                                assigned[x] = y
                                used.add(y)
                                n += 1
                            label = "initial_two_short"
                            if n > best.get(label, 0):
                                best[label] = n
                                counts[label] = 0
                                winners[label] = (row, rev, axis, 0, n, at, k, runs, returns, path)
                            if n == best.get(label, 0):
                                counts[label] += 1
                    if last-first < width:
                        continue
                    for at in range(first, last-width+1):
                        if at not in signatures:
                            signatures[at] = shape(edges[at:at+width])
                        for start in index.get(signatures[at], ()):
                            fwd = dict(zip(edges[at:at+width], template[start:start+width]))
                            used = set(fwd.values())
                            n = width
                            while start+n < len(template) and at+n < last:
                                x, y = edges[at+n], template[start+n]
                                if x in fwd:
                                    if fwd[x] != y:
                                        break
                                elif y in used:
                                    break
                                else:
                                    fwd[x] = y
                                    used.add(y)
                                n += 1
                            for category, eligible in (("any", True), ("initial", start == 0),
                                                       ("two_short", short)):
                                if not eligible or n < best.get(category, 0):
                                    continue
                                if n > best.get(category, 0):
                                    best[category] = n
                                    counts[category] = 0
                                    winners[category] = (row, rev, axis, start, n, at, k, runs, returns, path)
                                counts[category] += 1
    rows = {}
    for cat, (row, rev, axis, start, n, at, k, runs, returned, path) in winners.items():
        aligned = placed(path, at, n, donor, start, axis)
        lengths = [j-i for i, j in runs]
        rows[cat] = dict(edges=n, maximising_alignments=counts[cat], source_index=row,
                         reversed=rev, source_axis=axis.bit_length()-1, donor_offset=start,
                         path_offset=at, marked_run=k, other_nonterminal_native_runs=returned,
                         facet_run_edges=lengths, crossings=len(runs)-1,
                         ordered_vertices=aligned)
    return dict(count=total, ordered_vertices_u16le_sha256=paths_hash.hexdigest(),
                seed=width, maxima=rows, marked_run_counts=marked_counts,
                native_component_counts_with_two_short=native_counts_short,
                unconstrained_donor_longest_runs=longest_run)


def main():
    data = json.loads((M / "248-rooted-arm-capacity/parents.json").read_bytes())
    donor, = [r["path"][:90] for r in data["rows"] if r["donor_index"] == 59]
    report = {}
    for name in ("records", "near190", "pool189", "additional189"):
        bank = more_paths() if name == "additional189" else donors(name)[1]
        report[name] = scan(bank, donor)
        print(name, report[name]["count"], {k:v["edges"] for k,v in report[name]["maxima"].items()},
              flush=True)
    (HERE / "matches.json").write_text(json.dumps(report, separators=(",", ":"))+"\n", encoding="ascii")


if __name__ == "__main__":
    main()
