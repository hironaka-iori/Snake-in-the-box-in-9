"""Extend either end of each returned path, optionally replacing terminal vertices."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from search import normal

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "243-coil-opening"))
from open_coil import extensions, verify


def search(inputs, trim, budget):
    donors = []
    sources = {}
    for path in inputs:
        content = path.read_bytes()
        sources[path.name] = sha256(content).hexdigest()
        data = json.loads(content)
        rows = data["witnesses"] if "witnesses" in data else data["paths"]
        donors.extend((path.name, i, row["path"]) for i, row in enumerate(rows))

    checked = set()
    counts = Counter()
    visits = 0
    witness = None
    unfinished = []
    for name, i, donor in donors:
        verify(donor, False)
        if not 0 <= trim <= len(donor) - 2 or len(donor) > 192:
            raise ValueError("Require a retained edge and a donor of at most 191 edges")
        for left in range(trim + 1):
            right = trim - left
            core = donor[left:len(donor)-right]
            key = normal(core)
            if key in checked:
                continue
            checked.add(key)
            run = extensions(core, 193, budget)
            status = run["status"]
            counts[status] += 1
            visits += run["nodes"]
            if status == "unfinished":
                unfinished.append([name, i, left, right])
            if status == "witness":
                candidate = run["path"]
                verify(candidate, False)
                assert len(candidate) == 193
                assert any(candidate[j:j+len(core)] == core for j in range(194-len(core)))
                witness = dict(source=name, row=i, trim_left=left, trim_right=right,
                               retained=core, path=candidate)
                break
        if witness is not None:
            break
    record = dict(sources=sources, target_edges=192, trim_total=trim, budget_per_core=budget,
                  input_rows=len(donors), searched_core_classes=len(checked), counts=counts,
                  visited=visits, unfinished=unfinished, witness=witness)
    source_digest = sha256(json.dumps(sources, sort_keys=True).encode()).hexdigest()
    out = HERE / f"endpoints-{source_digest[:16]}-{trim}-{budget}.json"
    pending = out.with_suffix(".pending")
    pending.write_text(json.dumps(record, separators=(",", ":"))+"\n", encoding="utf8")
    pending.replace(out)
    print(out.name, "core classes", len(checked), "outcomes", dict(counts), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("input", nargs="+", type=Path)
    cli.add_argument("--trim", type=int, default=0)
    cli.add_argument("--budget", type=int, default=200000)
    args = cli.parse_args()
    search(args.input, args.trim, args.budget)
