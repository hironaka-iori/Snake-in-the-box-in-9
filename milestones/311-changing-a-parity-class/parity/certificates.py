"""Generate and replay an exclusion tree for every surviving three-omission support."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from extend import CSC, HERE
from certify import augmented_edges, exclusion_tree, replay


def main(start, count):
    classes = json.loads((HERE / "classes.json").read_bytes())["classes"]
    rows = {}
    for volume in HERE.glob("omissions-3-from-*-stride-1-0.json"):
        for row in json.loads(volume.read_bytes())["complete_classes"]:
            rows[row["index"]] = row
    indices = list(range(start, min(start + count, len(classes))))
    stem = f"proofs-3-{start}-{indices[-1]+1}"
    volume = HERE / (stem + ".jsonl.gz")
    checked = {}
    records = []
    with TemporaryDirectory() as tmp, gzip.open(volume, "wt", encoding="ascii") as archive:
        directory = Path(tmp)
        exe = directory / "enumerate.exe"
        subprocess.run([str(CSC), "/nologo", "/optimize+", f"/out:{exe}", str(HERE / "Extensions.cs")], check=True)
        jobs = directory / "jobs"
        jobs.write_text("".join(f"{i} " + ",".join(map(str, classes[i]["points"])) + "\n" for i in indices), encoding="ascii")
        with subprocess.Popen([str(exe), str(jobs), "3", "192", "1", "0"], stdout=subprocess.PIPE, text=True) as proc:
            for line in proc.stdout:
                fields = line.split()
                if fields[0] == "P":
                    index = int(fields[1])
                    donors = set(classes[index]["points"])
                    emitted = 0
                elif fields[0] == "S":
                    omitted = set(map(int, fields[1].split(",")))
                    added = set(map(int, fields[2].split(",")))
                    assert len(omitted) == 3 and omitted <= donors and donors.isdisjoint(added)
                    support = (donors - omitted) | added
                    key = sum(1 << v for v in support)
                    emitted += 1
                    if key in checked:
                        continue
                    require_ends = len(support) == 96
                    assert len(support) >= 96
                    points, edges = augmented_edges(support, require_ends)
                    tree, _ = exclusion_tree(points, edges)
                    checked[key] = replay(key, tree, require_ends)
                    print(json.dumps([hex(key), require_ends, tree], separators=(",", ":")), file=archive)
                else:
                    assert fields[0] == "F"
                    frozen = rows[index]
                    assert int(fields[1]) == int(fields[2]) == frozen["surveyed"]
                    assert int(fields[3]) == frozen["surviving_starts"] and int(fields[4]) == frozen["subset_branches"]
                    assert int(fields[5]) == emitted == frozen["decisions"].get("proposals", 0)
                    records.append([index, emitted])
                    print(index, emitted, flush=True)
            assert proc.wait() == 0
    assert [i for i, _ in records] == indices
    result = dict(classes=records, distinct_supports=len(checked), replayed_nodes=sum(checked.values()),
                  trees_sha256=sha256(volume.read_bytes()).hexdigest())
    (HERE / (stem + ".json")).write_text(json.dumps(result, separators=(",", ":")) + "\n", encoding="ascii")


if __name__ == "__main__":
    start, count = map(int, sys.argv[1:])
    for first in range(start, start + count, 10):
        end = min(start + count, first + 10)
        report = HERE / f"proofs-3-{first}-{end}.json"
        if report.exists():
            previous = json.loads(report.read_bytes())
            volume = HERE / f"proofs-3-{first}-{end}.jsonl.gz"
            assert previous["trees_sha256"] == sha256(volume.read_bytes()).hexdigest()
            continue
        main(first, end-first)
