"""Split a wider reconstruction at a retained endpoint and forbid squares and hexagons."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "292-rebuilding-a-free-block"))
import closure
from proof_volumes import ProofVolumes

model = closure.degree_model
degree_formula = model.formula


def endpoint(pins, possible):
    ends = [v for v in pins if len(pins.intersection(closure.cube.NEAR[v])) == 1]
    choices = {v: sorted(set(closure.cube.NEAR[v]) & (possible-pins)) for v in ends}
    v = min(ends, key=lambda u: (len(choices[u]), u))
    return v, choices[v]


def small_cycles(dim, possible):
    for k in (2, 3):
        for axes in combinations(range(dim), k):
            offsets = [0]
            for j in axes:
                offsets += [offset ^ (1 << j) for offset in offsets]
            full = offsets[-1]
            for base in range(1 << dim):
                if base & full:
                    continue
                if k == 2:
                    face = [base ^ offset for offset in offsets]
                    if all(v in possible for v in face):
                        yield face
                else:
                    for omit in offsets[:4]:
                        cycle = [base ^ off for off in offsets if off not in (omit, full ^ omit)]
                        if all(v in possible for v in cycle):
                            yield cycle


def constrained(path, pins, dim, target, selected):
    f, x = degree_formula(path, pins, dim, target)
    possible = pins.union(x)
    _, choices = endpoint(pins, possible)
    assert selected is None or selected in choices
    for v in choices:
        f.clauses.append([x[v] if v == selected else -x[v]])
    for cycle in small_cycles(dim, possible):
        f.clauses.append([-x[v] for v in sorted(cycle) if v in x])
    return f, x


def main(start, seconds):
    dim, path = closure.donors()["changed-9"]
    case = next(c for c in closure.cases("changed-9", dim, path, 16, 80, 12) if c["start"] == start)
    pins = {path[i] for a,b in case["blocks"] for i in range(a,b+1)}
    possible = model.possibilities(dim, pins)
    port, choices = endpoint(pins, possible)
    out = HERE / "branches.jsonl"
    old = {r["id"]: r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    pack = ProofVolumes(HERE / "branches.zip")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        tools = closure.cube.rebuild.masks.compilers(work)
        for selected in [None, *choices]:
            key = case["id"] + "-p" + str(port) + "-" + str(selected)
            if old.get(key, {}).get("status") in ("excluded","witness"):
                continue
            job = dict(case, id=key, target=192, port=port, choices=choices, selected_neighbour=selected)
            def formula(path, pins, dim, target):
                return constrained(path, pins, dim, target, selected)
            with patch.object(model, "formula", formula):
                row = model.decision(job, seconds, work, tools, pack)
            if row["status"] == "witness":
                witness = row["path"]
                closure.cube.verify(witness)
                present = set(witness)
                assert pins <= present and present.intersection(choices) == ({selected} if selected is not None else set())
            with out.open("a", encoding="utf8") as f:
                f.write(json.dumps(row, separators=(",",":"))+"\n")
            print(key, row["status"], flush=True)
            if row["status"] == "witness":
                break


if __name__ == "__main__":
    main(*map(int,sys.argv[1:]))
