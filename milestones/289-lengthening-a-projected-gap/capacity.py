"""Decide which lengthened gaps admit a lift and find the best attainable length in each family."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_STORED, ZipFile
import json
import sys
from gap import HERE, design, focus, fixed, decide, rebuild, save


def capacity(extra, seconds):
    q = focus()
    minimum = len(q) - 1 + extra
    log = HERE / f"capacity-{extra}.jsonl"
    prior = [json.loads(l) for l in log.read_bytes().splitlines()] if log.exists() else []
    memo = {(r["offset"], r["gap"], r["target"]): r for r in prior}
    best = None
    with TemporaryDirectory() as tmp, ZipFile(HERE / f"capacity-{extra}-proofs.zip", "a", compression=ZIP_STORED) as pack, log.open("ab") as out:
        scratch = Path(tmp)
        tools = rebuild.masks.compilers(scratch)
        def query(off, gap, target):
            row = memo.get((off, gap, target))
            if row and row["status"] != "open":
                return row
            ref, anchors, left, right = design(q, off, gap, extra)
            row = decide(scratch, ref, 0, 9, anchors, target, 0, scratch, tools, seconds)
            row.update(offset=off, gap=gap, left=left, right=right)
            for field in ("domain_sizes", "anchors", "changed"):
                row.pop(field, None)
            if row["status"] == "excluded":
                proof = scratch / "proofs" / row["proof"]
                if proof.name not in pack.NameToInfo:
                    pack.write(proof, proof.name)
                proof.unlink()
            memo[off, gap, target] = row
            out.write((json.dumps(row, separators=(",", ":")) + "\n").encode())
            out.flush()
            return row
        for off in (0, 1):
            for gap in range(len(fixed(len(q), 2, off)) - 1):
                row = query(off, gap, minimum)
                if row["status"] != "witness":
                    continue
                while row["status"] == "witness":
                    best = max(best or 0, row["length"])
                    if best >= 192:
                        return
                    if best == 191:
                        break
                    row = query(off, gap, best + 1)
                print(extra, off, gap, "attained so far", best, flush=True)
    print("Finished", extra, best)


if __name__ == "__main__":
    capacity(*map(int, sys.argv[1:]))
