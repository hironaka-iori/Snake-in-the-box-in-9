"""Induced paths containing specified full-cube anchors, in any order and with free endpoints."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
MILESTONES = HERE.parent.parent
sys.path.insert(0, str(next(MILESTONES.glob("288-*"))))
from anchors import G, fixed, rebuild, verify

NEAR = {v: tuple(v ^ (1 << j) for j in range(9)) for v in range(512)}


def first_visits():
    source = next(MILESTONES.glob("290-*/seeds.json"))
    seed = json.loads(source.read_bytes())["9"]
    axis, path = seed["axis"], seed["path"]
    verify(path)
    assert len(path) == 192 and max(path) < 512
    first, projected = [], []
    for v in path:
        u = v & ~(1 << axis)
        if not projected or u != projected[-1]:
            first.append(v)
            projected.append(u)
    assert projected == seed["q"]
    return path, first


def prepare(parity):
    path, first = first_visits()
    return path, {first[i] for i in fixed(len(first), 2, parity)}


def thresholds(f, values, cap):
    """Output j (one-based) is equivalent to at least j true literals, up to cap."""
    if not values or cap <= 0:
        return []
    if len(values) == 1:
        return list(values)
    mid = len(values) // 2
    a = thresholds(f, values[:mid], cap)
    b = thresholds(f, values[mid:], cap)
    out = [f.variable() for _ in range(min(len(values), cap))]
    for i in range(len(a) + 1):
        for j in range(min(len(b), cap-i) + 1):
            n = i+j
            if n:
                f.clauses.append(([-a[i-1]] if i else []) + ([-b[j-1]] if j else []) + [out[n-1]])
            if n < len(out):
                # If out[n] is true, the left count exceeds i or the right exceeds j.
                f.clauses.append((a[i:i+1] + b[j:j+1]) + [-out[n]])
    return out


def formula(path, anchors, loss, target):
    f = G.Formula()
    allowed = sorted(v for v in range(512) if v not in anchors and len(anchors.intersection(NEAR[v])) <= 2)
    xs = {v: f.variable() for v in allowed}
    endpoints = []
    for v in sorted(anchors.union(allowed)):
        known = len(anchors.intersection(NEAR[v]))
        ns = [xs[u] for u in NEAR[v] if u in xs]
        off = [-xs[v]] if v in xs else []
        if known > 2:
            f.clauses.append(off)
            continue
        for triple in combinations(ns, 3-known):
            f.clauses.append(off + [-i for i in triple])
        if known == 2:
            continue
        e = f.variable()
        endpoints.append(e)
        if off:
            f.clauses.append([-e, xs[v]])
        for pair in combinations(ns, 2-known):
            f.clauses.append([-e] + [-i for i in pair])
        if known == 0:
            f.clauses.append(off + ns)
            for i in ns:
                f.clauses.append(off + [e, -i] + [j for j in ns if j != i])
        else:
            f.clauses.append(off + [e] + ns)
    ec = thresholds(f, endpoints, 3)
    f.clauses.append(ec[1:2])
    if len(ec) == 3:
        f.clauses.append([-ec[2]])
    seed = set(path)
    assert seed <= anchors.union(allowed)
    if loss is None:
        # Count selected vertices, including any length strictly above the target.
        f.at_most([-x for x in xs.values()], len(xs) + len(anchors) - target - 1)
    else:
        old = [-xs[v] for v in allowed if v in seed]
        extra = [xs[v] for v in allowed if v not in seed]
        cap = min(loss, len(old))
        difference = target + 1 - len(seed)
        losses = thresholds(f, old, cap+1)
        if len(losses) > cap:
            f.clauses.append([-losses[cap]])
        gains = thresholds(f, extra, max(0, cap+difference))
        for dropped in range(cap + 1):
            required = dropped + difference
            if required > 0:
                f.clauses.append(([-losses[dropped-1]] if dropped else []) + gains[required-1:required])
    return f, xs


def parts(vertices):
    unseen = set(vertices)
    groups = []
    while unseen:
        stack = [min(unseen)]
        unseen.remove(stack[0])
        component = []
        while stack:
            v = stack.pop()
            component.append(v)
            for u in NEAR[v]:
                if u in unseen:
                    unseen.remove(u)
                    stack.append(u)
        groups.append(component)
    return groups


def cycle_clause(cycle, anchors, xs):
    vertices = set(cycle)
    assert len(vertices) == len(cycle) >= 4 and vertices <= anchors.union(xs)
    assert len(parts(vertices)) == 1 and all(len(vertices.intersection(NEAR[v])) == 2 for v in vertices)
    return [-xs[v] for v in sorted(vertices) if v in xs]


def order(component):
    active = set(component)
    ends = [v for v in active if len(active.intersection(NEAR[v])) == 1]
    assert len(ends) == 2
    path = [min(ends)]
    while True:
        neighbours = active.intersection(NEAR[path[-1]])
        if len(path) > 1:
            neighbours.remove(path[-2])
        if not neighbours:
            break
        u, = neighbours
        path.append(u)
    assert len(path) == len(active)
    verify(path)
    return path


def store(name, row):
    tmp = name.with_suffix(".tmp")
    tmp.write_text(json.dumps(row, separators=(",", ":"))+"\n", encoding="utf-8")
    tmp.replace(name)


def certificate(f, cnf, trace, scratch, tools, digest, output):
    original = scratch / "original.gz"
    rebuild.masks.p.joins.archive(trace, original)
    trimmed = scratch / "trimmed.lrat"
    spool = scratch / "hints.bin"
    subprocess.run([str(tools[1]), str(len(f.clauses)), str(original), str(spool), str(trimmed)],
                   capture_output=True, check=True, timeout=120)
    dest = output / "proofs" / (digest + ".lrat.gz")
    dest.parent.mkdir(exist_ok=True)
    raw_digest = rebuild.masks.p.joins.archive(trimmed, dest)
    replay = rebuild.masks.p.check_proof(cnf, dest, tools[0])
    return dict(proof=dest.relative_to(output).as_posix(), raw_sha256=raw_digest, replay=replay)


def search(parity, loss, target, seconds, scratch):
    original, anchors = prepare(parity)
    return search_selected(original, anchors, f"parity-{parity}", loss, target, seconds, scratch,
                           HERE, dict(parity=parity))


def search_selected(original, anchors, case_id, loss, target, seconds, scratch, output, case_fields):
    output.mkdir(parents=True, exist_ok=True)
    f, xs = formula(original, anchors, loss, target)
    cnf, trace = scratch / "anchor.cnf", scratch / "proof.lrat"
    base = f.save(cnf)
    result = output / f"{case_id}-loss-{loss if loss is not None else 'all'}-target-{target}.json"
    previous = json.loads(result.read_bytes()) if result.exists() else {}
    if previous:
        assert previous["base_cnf_sha256"] == base
        if previous["status"] in ("excluded", "witness"):
            print(result.name, previous["status"], flush=True)
            return previous
    cuts = previous.get("cycles", [])
    for c in cuts:
        f.clauses.append(cycle_clause(c, anchors, xs))
    metadata = dict(**case_fields,loss=loss,target=target,anchors=sorted(anchors),base_cnf_sha256=base,
                    cycles=cuts,variables=f.count,seconds_budget=seconds)
    until = time.monotonic() + seconds
    while True:
        digest = f.save(cnf)
        row = dict(**metadata, cnf_sha256=digest, clauses=len(f.clauses), status="open")
        store(result, row)
        allowance = until - time.monotonic()
        if allowance <= 0:
            return row
        trace.unlink(missing_ok=True)
        try:
            proc = subprocess.run([str(G.SOLVER), "-q", "--seed=1", "--lrat", "--no-binary", str(cnf), str(trace)],
                                  capture_output=True, timeout=allowance)
        except subprocess.TimeoutExpired:
            return row
        if proc.returncode == 20:
            assert b"s UNSATISFIABLE" in proc.stdout
            tools = rebuild.masks.compilers(scratch)
            row.update(status="excluded", **certificate(f, cnf, trace, scratch, tools, digest, output))
            store(result, row)
            return row
        assert proc.returncode == 10 and b"s SATISFIABLE" in proc.stdout
        true = {int(w) for l in proc.stdout.splitlines() if l.startswith(b"v ") for w in l.split()[1:]}
        selected = anchors.union(v for v,x in xs.items() if x in true)
        assert len(selected) > target and (loss is None or len(set(original)-selected) <= loss)
        degrees = Counter(len(selected.intersection(NEAR[v])) for v in selected)
        assert degrees == {1:2, 2:len(selected)-2}
        before = len(cuts)
        for group in parts(selected):
            if all(len(selected.intersection(NEAR[v])) == 2 for v in group):
                c = sorted(group)
                f.clauses.append(cycle_clause(c, anchors, xs))
                cuts.append(c)
            elif len(group) > target and anchors.issubset(group) and (loss is None or len(set(original)-set(group)) <= loss):
                path = order(group)
                # Report the certificate state that generated this model; unrelated cycles need no cut.
                del cuts[before:]
                row.update(status="witness", path=path, length=len(path)-1, losses=sorted(set(original)-set(path)))
                store(result, row)
                return row
        assert len(cuts) > before


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parity", choices=("0", "1", "both"))
    parser.add_argument("loss", help="maximum omitted seed vertices, or all")
    parser.add_argument("seconds", type=int, help="search time per parity, excluding final proof replay")
    parser.add_argument("--target", type=int, default=192, help="minimum edge length")
    args = parser.parse_args()
    loss = None if args.loss == "all" else int(args.loss)
    if (loss is not None and loss < 0) or args.seconds <= 0 or args.target < 1:
        parser.error("Use a nonnegative loss, positive time and positive edge length.")
    for parity in ((0, 1) if args.parity == "both" else (int(args.parity),)):
        with TemporaryDirectory() as work:
            row = search(parity, loss, args.target, args.seconds, Path(work))
            print(parity, loss, row["status"], len(row["cycles"]), row.get("length"), flush=True)
            if row.get("length", 0) >= 192:
                break
