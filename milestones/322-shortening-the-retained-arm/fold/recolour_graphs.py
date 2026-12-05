"""Summarise direct archive adjacencies and locate the five eight-cube outputs."""
from collections import Counter, defaultdict
import gzip
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
MILESTONES = HERE.parents[1]
sys.path.insert(0, str(MILESTONES / "319-regrowing-reconstructed-arms"))
from regrow import key, source


def graph(bank):
    record = json.loads((HERE / (bank + "-recolour.json")).read_bytes())
    rows = record["rows"]
    neighbours = [set(row["destinations"]) - {row["donor"]} for row in rows]
    for vertex, adjacent in enumerate(neighbours):
        for other in adjacent:
            if vertex not in neighbours[other]:
                raise ValueError("Missing reverse edge in closed bank")
    unseen = set(range(len(rows)))
    components = []
    while unseen:
        start = min(unseen)
        group = {start}
        remaining = [start]
        while remaining:
            new = neighbours[remaining.pop()] - group
            group.update(new)
            remaining.extend(new)
        components.append(sorted(group))
        unseen -= group
    return dict(distinct_pairs=sum(map(len, neighbours)) // 2,
                component_sizes=dict(sorted(Counter(map(len, components)).items())),
                components=components)


def marked_projections(bank):
    count = 131 if bank == "records" else 1042
    dim, _, paths = source(bank, 0, count)
    groups = defaultdict(set)
    for donor, p in enumerate(paths):
        word = [(v ^ w).bit_length()-1 for v,w in zip(p, p[1:])]
        for a, b in combinations(range(dim), 2):
            def normal(sequence):
                coding = {a:0, b:0}
                output = bytearray()
                for axis in sequence:
                    if axis not in coding:
                        coding[axis] = len(coding)-1
                    output.append(coding[axis])
                return bytes(output)
            signature = min(normal(word), normal(reversed(word)))
            groups[signature].add(donor)
    largest = max(groups, key=lambda s: len(groups[s]))
    return dict(distinct_marked_words=len(groups),
                fibre_sizes=dict(sorted(Counter(map(len, groups.values())).items())),
                maximum_example=dict(signature=largest.hex(), donors=sorted(groups[largest])))


def eight_dimensional_outputs():
    bank = {key(p) for p in source("eight96", 0, 11)[2]}
    catalogue = MILESTONES / "267-fixed-arm-extensions/donor-paths.json.gz"
    for word, _ in json.loads(gzip.decompress(catalogue.read_bytes())):
        axes = bytes.fromhex(word)
        if len(axes) == 96:
            path = [0]
            for axis in axes:
                path.append(path[-1] ^ (1 << axis))
            bank.add(key(path))
    outputs = json.loads((HERE / "eight96-recolour.json").read_bytes())["outside"]
    return dict(catalogue_size=len(bank), comparisons=[
        dict(id=row["id"], donor=row["donor"], in_catalogue=key(row["vertices"]) in bank)
        for row in outputs])


if __name__ == "__main__":
    result = {bank: graph(bank) for bank in ("records", "near190")}
    for bank in result:
        result[bank]["marked_projections"] = marked_projections(bank)
    result["eight96"] = eight_dimensional_outputs()
    (HERE / "recolour-graphs.json").write_text(
        json.dumps(result, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")
    for bank in ("records", "near190"):
        row = result[bank]
        print(bank, row["distinct_pairs"], "pairs in", len(row["components"]), "components")
    print(result["eight96"])
