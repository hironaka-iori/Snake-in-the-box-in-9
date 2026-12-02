"""Rebuild any parity support containing the common sites of two placed records."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from extend import CSC, HERE, graph, labelled, orders, valid


def main(low, high, limit):
    paths = [r["vertex_sequence"] for r in json.loads((HERE.parents[2] / "work/bank9.json").read_bytes())]
    parents = {}
    for i, p in enumerate(paths):
        for side in (0, 1):
            parents.setdefault(frozenset(p[side::2]), []).append([i, side])
    cores = {}
    unique = list(parents)
    for i, a in enumerate(unique):
        for j, b in enumerate(unique[:i]):
            common = a & b
            if low <= len(a - b) <= high and common:
                cores.setdefault(common, []).append([i, j])
    selected = list(cores)
    rows = []
    witness = None
    with TemporaryDirectory() as tmp:
        w = Path(tmp)
        src = (HERE / "Extensions.cs").read_text(encoding="ascii").split("    static void Main(")[0]
        assert src.count("states++;") == src.count("int x=viable[j]") == 1
        src = src.replace("states++;", "if(states>=maximum){capped=true;return;} states++;")
        src = src.replace("int x=viable[j]", "if(capped)break; int x=viable[j]")
        src += (HERE / "SharedMain.cs").read_text(encoding="ascii")
        csharp = w / "Shared.cs"
        csharp.write_text(src, encoding="ascii")
        exe = w / "shared.exe"
        subprocess.run([str(CSC), "/nologo", "/optimize+", f"/out:{exe}", str(csharp)], check=True)
        jobs = w / "jobs"
        jobs.write_text("".join(f"{i} " + ",".join(map(str, sorted(core))) + "\n" for i, core in enumerate(selected)), encoding="ascii")
        with subprocess.Popen([str(exe), str(jobs), str(limit)], stdout=subprocess.PIPE, text=True) as proc:
            for line in proc.stdout:
                fields = line.split()
                if fields[0] == "P":
                    i = int(fields[1])
                    counts = Counter()
                elif fields[0] == "F":
                    calls, emitted, capped = map(int, fields[1:])
                    assert counts["graphs"] == emitted
                    rows.append(dict(pair_indices=cores[selected[i]], required=sorted(selected[i]), branches=calls,
                                     subset_cap=capped, decisions=counts))
                else:
                    assert fields[0] == "S"
                    added = set(map(int, fields[1].split(",")))
                    support = selected[i] | added
                    edges, ends = graph(support)
                    it, detail = orders(support, edges, ends, max(0, 192 - 2*(len(support)-1)), 200000)
                    q = next((q for order in it for q in labelled(order, edges, ends, 192, False)), None)
                    counts["graphs"] += 1
                    counts["nodes"] += detail["nodes"]
                    counts["caps"] += detail["cutoff"]
                    if q is not None:
                        valid(q, 9)
                        assert selected[i] <= set(q) and len(q) >= 193
                        witness = dict(vertices=q, edges=len(q)-1, required=sorted(selected[i]), sources=cores[selected[i]])
                        proc.terminate()
                        print("verified", len(q)-1, flush=True)
                        break
            else:
                assert proc.wait() == 0 and len(rows) == len(selected)
    result = dict(minimum_difference=low, maximum_difference=high, branch_limit=limit,
                  source_occurrences=[parents[a] for a in unique], total_cores=len(selected), rows=rows, witness=witness)
    (HERE / f"shared-{low}-{high}-{limit}.json").write_text(json.dumps(result, separators=(",", ":")) + "\n", encoding="ascii")
    print(len(rows), sum(r["branches"] for r in rows), sum(r["subset_cap"] for r in rows), bool(witness))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for field in ("low", "high", "limit"):
        parser.add_argument(field, type=int)
    main(**vars(parser.parse_args()))
