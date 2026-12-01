"""Search for a new record-length shape after removing every compatible image of the reference archive."""
import argparse
from functools import lru_cache
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import blocks
from corners import shape

cube = blocks.cube


def digest(value):
    return sha256(json.dumps(value, separators=(",", ":"), sort_keys=True).encode("ascii")).hexdigest()


def edges(path):
    return [(v ^ w).bit_length() - 1 for v, w in zip(path, path[1:])]


def signature(word):
    labels = tuple(dict.fromkeys(word))
    mapping = {v: i for i, v in enumerate(labels)}
    return bytes(mapping[v] for v in word), labels


@lru_cache(maxsize=1)
def records(dim):
    count = 191 if dim == 9 else 98
    bank = [(tag, tuple(p), tuple(edges(p))) for tag, n, p in blocks.inputs()
            if n == dim and len(p) == count+1 and (dim != 9 or tag.startswith("191-"))]
    assert len(bank) == (131 if dim == 9 else 1)
    for tag, p, word in bank:
        cube.verify(p)
        assert max(p) < 1 << dim and len(word) == count
    signatures = {shape(p) for tag, p, word in bank}
    assert len(signatures) == len(bank)
    return bank, signatures, digest([(tag, p) for tag, p, word in bank])


def affine(path, word, perm, mask):
    v = mask
    for j, k in enumerate(perm):
        if path[0] & (1 << j):
            v ^= 1 << k
    transformed = [v]
    for j in word:
        v ^= 1 << perm[j]
        transformed.append(v)
    return transformed


def archive_images(dim, path, intervals):
    bank, _, bank_sha = records(dim)
    if not intervals or any(not (0 <= lo <= hi < len(path)) for lo, hi in intervals):
        raise ValueError("At least one nonempty valid interval is required")
    pins = {path[i] for lo, hi in intervals for i in range(lo, hi+1)}
    lo, hi = max(intervals, key=lambda z: z[1]-z[0])
    segment = path[lo:hi+1]
    window = hi-lo
    # Both orientations of the pinned segment may occur in the reference path.
    matches = {}
    for run in (segment, segment[::-1]):
        key, labels = signature(edges(run))
        matches.setdefault(key, []).append((run[0], labels))
    bits = set(range(dim))
    literals = {}
    counts = dict(reference_windows=0, oriented_signature_matches=0, complete_maps=0)
    for tag, old, word in bank:
        for start in range(len(old)-window):
            counts["reference_windows"] += 1
            key, source = signature(word[start:start+window])
            for destination, target in matches.get(key, []):
                counts["oriented_signature_matches"] += 1
                unused = sorted(bits.difference(source))
                for extension in permutations(sorted(bits.difference(target))):
                    mapping = dict(zip(source, target))
                    mapping.update(zip(unused, extension))
                    perm = [mapping[i] for i in range(dim)]
                    counts["complete_maps"] += 1
                    shift = destination ^ sum(1 << k for j, k in enumerate(perm) if old[start] & (1 << j))
                    transformed = affine(old, word, perm, shift)
                    vertices = frozenset(transformed)
                    if not pins <= vertices or vertices in literals:
                        continue
                    # Direct adjacency inventory checks the entire induced graph.
                    assert len(vertices) == len(transformed)
                    for j, v in enumerate(transformed):
                        incident = vertices.intersection(cube.NEAR[v])
                        assert incident == set(transformed[max(0,j-1):j] + transformed[j+1:j+2])
                    literals[vertices] = dict(donor=tag, perm=perm, translation=shift,
                                              vertices_hex=format(sum(1 << v for v in vertices),"x"))
    ordered = sorted(literals, key=lambda vs: tuple(sorted(vs)))
    coverage = dict(archive_sha256=bank_sha, reference_count=len(bank), pinned_window=[lo,hi], **counts,
                    images=[literals[vs] for vs in ordered])
    return pins, ordered, coverage


def search(job, seconds, loss):
    dim, path, target = job["dimension"], job["path"], job["target"]
    bank, canonical, _ = records(dim)
    record_length = len(bank[0][1])-1
    if target < record_length:
        raise ValueError("Target must be at least the archived record length")
    pins, images, coverage = archive_images(dim, path, job["blocks"])
    f, xs = blocks.encode(path, pins, loss, target, dim)
    for vs in images:
        # The pinned sites are constants. All other sites in a compatible
        # image survived the initial local degree screen.
        assert vs-pins <= xs.keys()
        f.clauses.append([-xs[v] for v in sorted(vs-pins)])
    output = HERE/"decisions"
    output.mkdir(exist_ok=True)
    case = job["id"]+f"-target{target}-loss"+("all" if loss is None else str(loss))
    cfile = output/(case+"-images.json")
    file = output/(case+".json")
    cube.store(cfile, coverage)
    fields = dict(seed=job["seed"],seed_sha256=digest(path),blocks=job["blocks"],target=target,loss=loss,
                  dimension=dim,compatible_images=len(images),coverage=cfile.name,coverage_sha256=digest(coverage))
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        cnf, trace = scratch/"case.cnf", scratch/"trace.lrat"
        base = f.save(cnf)
        previous = json.loads(file.read_bytes()) if file.exists() else {}
        if previous:
            assert previous["base_sha256"] == base and previous["coverage_sha256"] == fields["coverage_sha256"]
            if previous["status"] != "open":
                return previous
        cuts = previous.get("cycles", [])
        for c in cuts:
            f.clauses.append(cube.cycle_clause(c, pins, xs))
        until = time.monotonic()+seconds
        while True:
            stamp = f.save(cnf)
            row = dict(**fields,base_sha256=base,cnf_sha256=stamp,cycles=list(cuts),status="open",seconds=seconds)
            cube.store(file,row)
            remaining = until-time.monotonic()
            if remaining <= 0:
                return row
            trace.unlink(missing_ok=True)
            try:
                solver = subprocess.run([str(cube.G.SOLVER),"-q","--seed=1","--lrat","--no-binary",str(cnf),str(trace)],
                                        capture_output=True,timeout=remaining)
            except subprocess.TimeoutExpired:
                return row
            if solver.returncode == 20:
                tools = cube.rebuild.masks.compilers(scratch)
                row.update(status="excluded",**cube.certificate(f,cnf,trace,scratch,tools,stamp,output))
                cube.store(file,row)
                return row
            assert solver.returncode == 10
            true = {int(w) for line in solver.stdout.splitlines() if line.startswith(b"v ") for w in line.split()[1:]}
            selected = pins | {v for v,x in xs.items() if x in true}
            for group in cube.parts(selected):
                if all(len(selected.intersection(cube.NEAR[v])) == 2 for v in group):
                    cycle = sorted(group)
                    cuts.append(cycle)
                    f.clauses.append(cube.cycle_clause(cycle,pins,xs))
                elif pins <= set(group) and len(group)>target and (loss is None or len(set(path)-set(group))<=loss):
                    witness = cube.order(group)
                    cube.verify(witness)
                    assert max(witness) < 1<<dim and shape(witness) not in canonical
                    assert all(not vs <= set(witness) for vs in images)
                    row.update(status="witness",length=len(witness)-1,path=witness,omitted=len(set(path)-set(witness)))
                    cube.store(file,row)
                    return row
            assert len(cuts)>len(row["cycles"])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("seed")
    ap.add_argument("trim", type=int)
    ap.add_argument("width", type=int)
    ap.add_argument("stride", type=int)
    ap.add_argument("seconds", type=int)
    ap.add_argument("--starts", help="comma-separated explicit starts, replacing the grid")
    ap.add_argument("--target", type=int)
    ap.add_argument("--loss", type=int)
    args = ap.parse_args()
    dim, path = blocks.donors()[args.seed]
    target = args.target or (191 if dim==9 else 98)
    if args.starts is None:
        jobs = blocks.cases(args.seed,dim,path,args.trim,args.width,args.stride)
    else:
        jobs = [dict(id=f"{args.seed}-t{args.trim}-w{args.width}-s{s}",seed=args.seed,dimension=dim,path=path,
                     blocks=blocks.blocks(len(path),args.trim,s,args.width)) for s in map(int,args.starts.split(","))]
    for job in jobs:
        job["target"] = target
        result = search(job,args.seconds,args.loss)
        print(job["id"],result["status"],result.get("length"),result["compatible_images"],flush=True)
        if result.get("length",0)>191 and dim==9:
            break
