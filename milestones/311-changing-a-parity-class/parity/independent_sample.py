"""Compare two independent subset enumerations on distributed three-omission cases."""
import argparse
from itertools import combinations
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from extend import CSC, HERE


def survivors(executable, arguments, primary, triples):
    found = set()
    position = -1
    with subprocess.Popen([str(executable), *map(str, arguments)], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            columns = line.split()
            if columns[0] == "P" and not primary:
                position += 1
                assert int(columns[1]) == position
            if columns[0] != "S":
                continue
            if primary:
                omission = tuple(map(int, columns[1].split(",")))
                additions = tuple(map(int, columns[2].split(",")))
            else:
                omission = triples[position]
                additions = tuple(map(int, columns[1].split(",")))
            found.add((omission, tuple(sorted(additions))))
        assert proc.wait() == 0
    if not primary:
        assert position + 1 == len(triples)
    return found


def main(stride):
    bank = json.loads((HERE / "classes.json").read_bytes())["classes"]
    old = HERE.parents[1] / "310-recombining-missing-face-snakes/parity"
    records = []
    with TemporaryDirectory() as tmp:
        w = Path(tmp)
        sources = [HERE / "Extensions.cs", old / "AuditSupports.cs"]
        executables = [w / "incremental.exe", w / "direct.exe"]
        for s, exe in zip(sources, executables):
            subprocess.run([str(CSC), "/nologo", "/optimize+", f"/out:{exe}", str(s)], check=True)
        for i, row in enumerate(bank):
            a = row["points"]
            phase = (137 * i) % stride
            triples = [D for rank, D in enumerate(combinations(a, 3)) if rank % stride == phase]
            jobs = w / "jobs"
            jobs.write_text(f"{i} " + ",".join(map(str, a)) + "\n", encoding="ascii")
            left = survivors(executables[0], [jobs, 3, 192, stride, phase], True, triples)
            with jobs.open("w", encoding="ascii") as f:
                for j, D in enumerate(triples):
                    print(j, ",".join(str(v) for v in a if v not in D), ",".join(map(str, D)), file=f)
            right = survivors(executables[1], [jobs, 192], False, triples)
            assert left == right
            records.append(dict(index=i, phase=phase, omission_sets=len(triples), supports=len(right)))
    report = dict(stride=stride, classes=records, enumerator_sha256=[sha256(s.read_bytes()).hexdigest() for s in sources])
    (HERE / f"independent-stride-{stride}.json").write_text(json.dumps(report, separators=(",", ":")) + "\n", encoding="ascii")
    print(sum(r["omission_sets"] for r in records), sum(r["supports"] for r in records))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("stride", type=int)
    main(**vars(parser.parse_args()))
