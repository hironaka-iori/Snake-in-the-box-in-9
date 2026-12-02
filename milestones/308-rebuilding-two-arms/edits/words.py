"""Enumerate a single inserted transition and a bounded number of substitutions."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
sys.path.insert(0, str(M / "305-rebuilding-the-middle/translated"))
from slide import CSC, banks, key


def main(args):
    donors, labels, archive, _, dimension = banks("q8" if args.group == "control8" else "records")
    if args.group == "control8":
        inputs = json.loads((M / "276-partners-of-optimal-arms/input-arms.json").read_bytes())
        donors = [inputs["published"]["Carlson"]["geometric_vertices"][:-1]]
    elif args.group == "control9":
        donors = [donors[0][:-1]]
    last = min(args.stop or len(donors), len(donors))
    high = min(args.high, len(donors[0])-1)
    assert 0 <= args.start < last and 0 <= args.low <= high
    raw = "\n".join(",".join(map(str,q)) for q in donors) + "\n"
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        bank, exe, log = work/"bank", work/"words.exe", work/"result"
        bank.write_text(raw, encoding="ascii")
        subprocess.run([CSC, "/nologo", "/optimize+", f"/out:{exe}", HERE/"Words.cs"], check=True)
        subprocess.run(list(map(str, [exe, bank, dimension, args.edits, args.start, last, args.low, high, log])), check=True)
        rows, hits = [], []
        for line in log.read_text().splitlines():
            tag, *values = line.split()
            if tag == "ROW":
                rows.append(list(map(int,values)))
                continue
            assert tag == "PATH"
            source, rev, cut, left = map(int,values[:4])
            q = list(map(int,values[4].split(",")))
            p = donors[source][::-1] if rev else donors[source]
            assert len(q) == len(p)+1 == len(set(q))
            assert all(0 <= v < 1<<dimension for v in q)
            assert all((v^u).bit_count()==1 for v,u in zip(q,q[1:]))
            assert sum((v^u).bit_count()==1 for i,v in enumerate(q) for u in q[i+1:]) == len(q)-1
            steps = [v^u for v,u in zip(q,q[1:])]
            after_deletion = steps[:cut] + steps[cut+1:]
            edits = [i for i,(a,b) in enumerate(zip(after_deletion,[v^u for v,u in zip(p,p[1:])])) if a!=b]
            assert len(edits)<=args.edits and sum(i<cut for i in edits)==left
            hit = dict(source=source, reversed=rev, cut=cut, changed_indices=edits, vertices=q, archive=archive.get(key(q)))
            hits.append(hit)
            if dimension==9 and len(q)>=193:
                (HERE.parent/"longer-snake.json").write_text(json.dumps(hit)+"\n")
    complete = not hits and len(rows)==last-args.start and all(row[1]==2*(high-args.low+1) for row in rows)
    result = dict(group=args.group, dimension=dimension, edit_limit=args.edits, source_range=[args.start,last],
                  cut_range=[args.low,high], source_sha256=sha256((HERE/"Words.cs").read_bytes()).hexdigest(),
                  bank_sha256=sha256(raw.encode("ascii")).hexdigest(), complete_negative=complete,
                  columns=["donor","oriented_cuts","left_arms","openings","right_nodes","suffix_queries"], rows=rows, witnesses=hits)
    name = f"{args.group}-k{args.edits}-{args.start}-{last}-cuts{args.low}-{high}"
    (HERE/(name+".json")).write_text(json.dumps(result,separators=(",",":"))+"\n")
    print(name, [sum(row[i] for row in rows) for i in range(1,6)], "witness lengths", [len(h["vertices"])-1 for h in hits], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("group", choices=["records","control8","control9"])
    parser.add_argument("edits", type=int)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    parser.add_argument("--low", type=int, default=0)
    parser.add_argument("--high", type=int, default=191)
    main(parser.parse_args())
