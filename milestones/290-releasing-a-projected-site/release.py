"""Rebuild around one released anchor of the changed 191, with lower-dimensional comparisons."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_STORED, ZipFile
import json
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = next(HERE.parent.glob("288-*"))
sys.path.insert(0, str(PREVIOUS))
from anchors import decide, fixed, options, rebuild, save, verify
from corners import inputs, project


def seeds():
    examples = json.loads((PREVIOUS / "summary.json").read_bytes())["longest_saved_changed_examples"]
    records = [json.loads(line) for line in (PREVIOUS / "archive-results.jsonl").read_bytes().splitlines()]
    result = {}
    for dimension in (9, 8):
        example = examples[str(dimension)]
        row = next(r for r in records if r["key"] == example["key"] and r["offset"] == example["offset"])
        path = row["different"]["path"]
        name, axis = example["donor_axis"]
        verify(path)
        result[str(dimension)] = dict(name=name, dimension=dimension, axis=axis, path=path, q=project(path, axis))
    name, dim, path = next(record for record in inputs() if record[0].startswith("q8-98-"))
    axis = min(range(dim), key=lambda a: (len(project(path, a)), a))
    verify(path)
    result["98"] = dict(name=name, dimension=dim, axis=axis, path=path, q=project(path, axis))
    return result


def released(q, parity, index, change):
    old = fixed(len(q), 2, parity)
    j = old.index(index)
    left, right = old[j-1], old[j+1]
    kept = [i for i in old if i != index]
    return left, right, [(i if i <= left else i + change, q[i]) for i in kept]


def reference(placements, axis, dimension):
    q = [None] * (placements[-1][0] + 1)
    for i, v in placements:
        q[i] = v
    indices = [i for i, v in placements]
    domains = options(q, axis, dimension, indices)
    for i, row in enumerate(domains):
        if q[i] is None and row:
            q[i] = row[0]
    return q, indices


def calculate(seed, change, task, seconds):
    bank = seeds()
    save(HERE / "seeds.json", bank)
    data = bank[seed]
    q, axis, dim = (data[k] for k in ("q", "axis", "dimension"))
    label = f"{seed}-{change:+d}-{task}"
    file = HERE / (label + ".jsonl")
    old = [json.loads(line) for line in file.read_bytes().splitlines()] if file.exists() else []
    done = {(r["parity"], r["index"]): r for r in old}
    if any(r.get("length", 0) >= 192 and dim == 9 for r in old):
        return
    target = {"long": 192 if dim == 9 else 99, "any": len(q) - 1 + change,
              "record": 191 if dim == 9 else 98}.get(task)
    if target is None:
        target = int(task)
    with TemporaryDirectory() as temp, ZipFile(HERE / (label + ".zip"), "a", ZIP_STORED) as pack, file.open("ab") as log:
        scratch = Path(temp)
        tools = rebuild.masks.compilers(scratch)
        for parity in (0, 1):
            for i in sorted(fixed(len(q), 2, parity)[1:-1], key=lambda i: (abs(i-5), i)):
                if done.get((parity, i), {}).get("status") in ("witness", "excluded"):
                    continue
                left, right, placements = released(q, parity, i, change)
                ref, indices = reference(placements, axis, dim)
                row = decide(scratch, ref, axis, dim, indices, target, 0, scratch, tools, seconds)
                if row["status"] == "excluded":
                    proof = scratch / "proofs" / row["proof"]
                    if proof.name not in pack.NameToInfo:
                        pack.write(proof, proof.name)
                    proof.unlink()
                row.pop("anchors")
                row.pop("domain_sizes")
                row.pop("changed", None)
                row.update(parity=parity, index=i, left=left, right=right)
                log.write((json.dumps(row, separators=(",", ":"))+"\n").encode())
                log.flush()
                if row.get("length", 0) >= 192 and dim == 9:
                    print("Longer construction", seed, i, row["length"], flush=True)
                    return
        print(label, "complete", flush=True)


if __name__ == "__main__":
    seed, change, task, seconds = sys.argv[1:]
    calculate(seed, int(change), task, int(seconds))
