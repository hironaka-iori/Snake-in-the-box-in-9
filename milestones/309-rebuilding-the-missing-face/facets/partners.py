"""Join the marked halves of constructed snakes to every facet of the Round 299 catalogue."""
import argparse
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROUND = HERE.parent
MILESTONES = ROUND.parent
sys.path.insert(0, str(MILESTONES / "299-generated-facets/audit"))
spec = spec_from_file_location("catalogue_closure299", Path(sys.path[0]) / "closure.py")
closure = module_from_spec(spec)
spec.loader.exec_module(closure)

CSC = Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")
ENGINE = MILESTONES / "298-facet-reconstruction/join/forest_join.cs"
MASK = 434365980


def seed_paths(minimum):
    entries = [json.loads((ROUND / "transplant/snake-187.json").read_bytes())]
    entries.extend(json.loads((ROUND / "transplant/high-seeds.json").read_bytes())["seeds"])
    files = sorted((ROUND / "grow").glob("trade-*.json"))
    files.append(ROUND / "grow/first-assembly-normalised.json")
    for file in files:
        entries.extend(json.loads(file.read_bytes())["entries"])
    paths = set()
    tables = {}
    for e in entries:
        if e["edges"] < minimum:
            continue
        p = e["vertices"]
        mask = sum(1 << v for v in p if v < 32)
        if mask not in tables:
            sites = [v for v in range(32) if mask >> v & 1]
            for axes in permutations(range(5)):
                perm = [sum((v >> i & 1) << a for i, a in enumerate(axes)) for v in range(32)]
                shifts = [t for t in range(32) if sum(1 << (t ^ perm[v]) for v in sites) == MASK]
                if shifts:
                    tables[mask] = [shifts[0] ^ x for x in perm]
                    break
        table = tables[mask]
        paths.add(tuple((v & ~31) | table[v & 31] for v in p))
    return sorted(paths)


def projected(path, axis, side):
    low = (1 << axis) - 1
    return bytes(sorted((v & low) | ((v >> (axis+1)) << axis)
                        for v in path if (v >> axis) & 1 == side))


def compile_engine(work):
    # Put just the marked facets in the table. Scan every partner with 0, 1
    # or 2 endpoints. This also covers both orientations of a mixed split.
    source = ENGINE.read_text(encoding="utf8")
    for old, new in [
        ("new int[]{0,1}", "new int[]{0,1,2}"),
        ("foreach(var f in banks)foreach(var a in Variants(f,e))",
         "foreach(var f in banks)if(f.id>=novelThreshold)foreach(var a in Variants(f,e))"),
        ("(e==0 || a.forest.id<=b.forest.id) && Join(b,a)", "Join(b,a)")]:
        assert source.count(old) == 1
        source = source.replace(old, new)
    cs = work / "MarkedPartners.cs"
    cs.write_text(source, encoding="ascii")
    exe = work / "partners.exe"
    subprocess.run([str(CSC), "/nologo", "/optimize+", f"/out:{exe}", str(cs)], check=True)
    return exe


def main(minimum, target):
    bank, level, sources = closure.snapshot(7)
    catalogue = len(bank)
    assert level == 7 and catalogue == 22526
    seeds = seed_paths(minimum)
    marked, controls = set(), set()
    for p in seeds:
        assert sum(1 << v for v in p if v < 32) == MASK
        for axis in range(5, 9):
            marked.add(projected(p, axis, 0))
            controls.add(projected(p, axis, 1))
    bank.extend(sorted(controls.difference(bank)))
    start = len(bank)
    bank.extend(sorted(marked))
    results, counts, status = [], [], None
    with TemporaryDirectory() as directory:
        work = Path(directory)
        exe = compile_engine(work)
        points = work / "points"
        with points.open("w", encoding="ascii") as out:
            for i, row in enumerate(bank):
                print(i, *row, file=out)
        cmd = [str(exe), str(points), "8", str(target), "192", "-1", "census",
               str(start), "0", "-", "0", str(len(bank))]
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True) as process:
            for line in process.stdout:
                tok = line.split()
                if tok[0] == "PART":
                    counts.append(list(map(int, tok[1:])))
                elif tok[0] == "PATH":
                    i, j, code, offset = map(int, tok[1:5])
                    q = [int(x) ^ 256 for x in tok[5].split(",")]
                    perm = [(code >> (3*(7-k))) & 7 for k in range(8)]
                    assert sorted(perm) == list(range(8)) and j >= start
                    other = {256 + (offset ^ sum(((v >> k) & 1) << perm[k] for k in range(8))) for v in bank[i]}
                    assert set(q) == set(bank[j]) | other and len(set(q)) == len(q)
                    assert sum(1 << v for v in q if v < 32) == MASK
                    assert all(((a ^ b).bit_count() == 1) == (v == u+1)
                               for u, a in enumerate(q) for v, b in enumerate(q[u+1:], u+1))
                    results.append(dict(edges=len(q)-1, vertices=q, marked=j-start, partner=i,
                                        axes=perm, translation=offset))
                else:
                    assert tok[0] in ("DONE", "STOP")
                    status = tok[0]
            assert process.wait() == 0 and status is not None
    result = dict(minimum_seed=minimum, target=target, seeds=len(seeds), catalogue=catalogue,
                  catalogue_sha256=closure.fingerprint(bank[:catalogue]), catalogue_sources=sources,
                  marked=[list(p) for p in sorted(marked)], extra_partners=[list(p) for p in bank[catalogue:start]],
                  all_partners=len(bank), engine_sha256=sha256(ENGINE.read_bytes()).hexdigest(),
                  finished=status, counts=counts, shape_lengths=Counter(r["edges"] for r in results), witnesses=results)
    assert status == "DONE" or max(r["edges"] for r in results) >= 192
    name = HERE / f"seeds-{minimum}-target-{target}.json"
    name.write_text(json.dumps(result, separators=(",", ":"))+"\n", encoding="ascii")
    print(len(seeds), len(marked), len(bank), counts, result["shape_lengths"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("minimum", type=int)
    parser.add_argument("target", type=int)
    args = parser.parse_args()
    main(args.minimum, args.target)
