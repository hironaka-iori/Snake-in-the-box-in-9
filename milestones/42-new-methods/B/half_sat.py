#!/usr/bin/env python3
"""Exact SAT version of onecross_half: for each one-crossing bank 191 (entry, axis), keep
one half K (an induced Q8 path from the crossing vertex v) and decide whether an induced
Q8 path from v, disjoint from K otherwise, of >= 191-|K| edges exists (=> a 192).
usage: half_sat.py TIMEOUT [JOBSPEC ...]   JOBSPEC = entry:axis:keepA|keepB
Results are appended to logs/half_results.txt; finished jobs are skipped (resumable).
"""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from onecross_sat import solve, check

def proj(v, ax):
    return (v & ((1 << ax) - 1)) | ((v >> (ax + 1)) << ax)

def jobs():
    bank = json.load(open(os.path.join(HERE, "../../../work/bank9.json")))
    out = []
    for k, e in enumerate(bank):
        s = e["vertex_sequence"]
        tr = [(s[i] ^ s[i + 1]).bit_length() - 1 for i in range(len(s) - 1)]
        for ax in range(9):
            idx = [i for i, t in enumerate(tr) if t == ax]
            if len(idx) != 1: continue
            c = idx[0]
            A = [proj(u, ax) for u in s[:c + 1]][::-1]
            B = [proj(u, ax) for u in s[c + 1:]]
            v = A[0]
            A = [u ^ v for u in A]; B = [u ^ v for u in B]
            out.append((f"{k}:{ax}:keepA", A)); out.append((f"{k}:{ax}:keepB", B))
    return out

if __name__ == "__main__":
    tl = float(sys.argv[1]); want = set(sys.argv[2:])
    res = os.path.join(HERE, "logs/half_results.txt")
    done = set()
    if os.path.exists(res):
        done = {l.split()[0] for l in open(res) if l.strip()}
    for tag, K in jobs():
        if want and tag not in want: continue
        if tag in done: continue
        t0 = time.time()
        LK = len(K) - 1
        st, q, it, nc = solve(9, LK, 191 - LK, tl, fixA=K, log=lambda m: print(tag, m, flush=True))
        msg = f"{tag} |K|={LK} need>={191-LK} {st} iters={it} cuts={nc} {time.time()-t0:.0f}s"
        if q:
            err = check(9, q)
            msg += f" edges={len(q)-1} check={'OK' if err is None else err} : " + " ".join(map(str, q))
        print(msg, flush=True)
        with open(res, "a") as f: f.write(msg + "\n")
