#!/usr/bin/env python3
"""One-crossing 192 test, one half at a time.

A Q9 snake that uses coordinate AX exactly once is two Q8 snakes A and B that share one
endpoint v (the crossing) and are otherwise vertex-disjoint; its length is |A|+|B|+1
edges.  Given a snake S with one AX crossing, keep one half fixed and ask CP-SAT for an
induced path in Q8 that starts at v, avoids the fixed half and has >= TARGET edges.
TARGET = 191 - |fixed half| decides whether a 192 exists with that half kept.

usage: onecross_half.py SNAKE_JSON_INDEX|-f FILE  [workers] [seconds]
  Reads work/bank9.json entries with exactly one crossing on some axis; for each such
  (entry, axis, side) it solves keep-side and prints the maximum found / status.
"""
import sys, json, time, os
from ortools.sat.python import cp_model

HERE = os.path.dirname(os.path.abspath(__file__))


def proj(v, ax):
    return (v & ((1 << ax) - 1)) | ((v >> (ax + 1)) << ax)


def solve_half(fixed, v, target, workers, tl):
    """Longest induced path in Q8 from v avoiding `fixed` (a set not containing v),
    with at least target edges.  Returns (status, path)."""
    V = 256
    avail = [u for u in range(V) if u not in fixed]
    m = cp_model.CpModel()
    x = {u: m.NewBoolVar(f"x{u}") for u in avail}
    D = V
    arcs = []
    for u in avail:
        arcs.append((u, u, x[u].Not()))
        t = m.NewBoolVar(f"t{u}")
        arcs.append((u, D, t)); m.AddImplication(t, x[u])
    s = m.NewBoolVar("s"); arcs.append((D, v, s)); m.Add(s == 1)
    for u in avail:
        for i in range(8):
            w = u ^ (1 << i)
            if w in x and u < w:
                a = m.NewBoolVar(""); b = m.NewBoolVar("")
                arcs.append((u, w, a)); arcs.append((w, u, b))
                m.AddBoolOr([x[u].Not(), x[w].Not(), a, b])
                for z in (a, b):
                    m.AddImplication(z, x[u]); m.AddImplication(z, x[w])
    m.Add(x[v] == 1)
    m.AddCircuit(arcs)
    m.Add(sum(x.values()) >= target + 1)
    # no fully selected 4-cycle
    for i in range(8):
        for j in range(i + 1, 8):
            for u in range(V):
                if not u & ((1 << i) | (1 << j)):
                    sq = [u, u | 1 << i, u | 1 << i | 1 << j, u | 1 << j]
                    if all(q in x for q in sq):
                        m.AddBoolOr([x[q].Not() for q in sq])
    sol = cp_model.CpSolver()
    sol.parameters.num_workers = workers
    sol.parameters.max_time_in_seconds = tl
    r = sol.Solve(m)
    path = None
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        path = [u for u in avail if sol.Value(x[u])]
    return sol.StatusName(r), path


def order_path(vs, v):
    S = set(vs); out = [v]; prev = None
    while True:
        nx = [w for w in (out[-1] ^ (1 << i) for i in range(8)) if w in S and w != prev]
        if not nx: break
        prev = out[-1]; out.append(nx[0])
        if len(out) > len(S): break
    return out


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    tl = float(sys.argv[2]) if len(sys.argv) > 2 else 600
    only = sys.argv[3] if len(sys.argv) > 3 else None
    bank = json.load(open(os.path.join(HERE, "../../../work/bank9.json")))
    jobs = []
    for k, e in enumerate(bank):
        s = e["vertex_sequence"]
        tr = [(s[i] ^ s[i + 1]).bit_length() - 1 for i in range(len(s) - 1)]
        for ax in range(9):
            idx = [i for i, t in enumerate(tr) if t == ax]
            if len(idx) != 1: continue
            c = idx[0]
            A = [proj(u, ax) for u in s[:c + 1]][::-1]   # from v outwards
            B = [proj(u, ax) for u in s[c + 1:]]
            assert A[0] == B[0]
            for side, keep, other in (("keepA", A, B), ("keepB", B, A)):
                jobs.append((k, ax, side, keep, other))
    print(f"{len(jobs)} jobs", flush=True)
    for (k, ax, side, keep, other) in jobs:
        tag = f"{k}:{ax}:{side}"
        if only and only != tag: continue
        v = keep[0]
        target = 191 - (len(keep) - 1) - int(os.environ.get("SLACK", "0"))
        t0 = time.time()
        st, path = solve_half(set(keep) - {v}, v, target, workers, tl)
        msg = f"entry {k} axis {ax} {side} |keep|={len(keep)-1} |other|={len(other)-1} target={target} {st} {time.time()-t0:.0f}s"
        if path:
            pth = order_path(path, v)
            msg += f" found={len(pth)-1}"
            # rebuild Q9 snake: other half in face 0 reversed, keep in face 1
            q9 = [u for u in pth[::-1]] + [u | 256 for u in keep]
            # lift Q8 (bits 0..7) to Q9 with crossing coordinate 8
            from check import check
            err = check(9, q9)
            msg += f" check={'OK' if not err else err} edges={len(q9)-1}"
            if not err and len(q9) - 1 >= 192:
                msg += " FOUND192 : " + " ".join(map(str, q9))
        print(msg, flush=True)


if __name__ == "__main__":
    main()
