#!/usr/bin/env python3
"""Cube-and-conquer for the full one-crossing Q9 question (192 edges, one crossing).

Normal form: crossing vertex v=0 of Q8, A starts 0->1 (bit 0), B starts 0->2 (bit 1),
|A| = LA >= |B|, LA in {96,97,98}, |B| >= 191-LA.  The remaining symmetry Sym{2..7} is
broken by the cube itself: in the concatenated transition sequence (A prefix after its first
step, then B prefix after its first step) coordinates >= 2 first appear in the order
2,3,4,...  (lex-leader constraints of the monolithic model are therefore switched OFF).
A cube fixes the first KA+1 vertices of A and the first KB+1 vertices of B (both induced,
disjoint except 0).  Setting the prefix vertices to 'in A' forces them to be A's prefix,
because A's induced subgraph is a path ending at 0.

usage: onecross_cubes.py list KA KB              -> prints number of cubes
       onecross_cubes.py solve KA KB IDX TL      -> solves cube IDX, prints one result line
cube index IDX runs over LA x prefixes (LA outer).
"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from onecross_sat import solve, check

N = int(os.environ.get("OC_N", "9"))          # calibration: OC_N=7 OC_LAS=26,25 OC_T=49
D = N - 1
LAS = tuple(int(x) for x in os.environ.get("OC_LAS", "98,97,96").split(","))
T = int(os.environ.get("OC_T", "191"))         # |A|+|B| target


def ext(path, forbid, k, seq, nextc, out):
    """extend induced path `path` by k more steps; seq = transitions so far (coords>=2 order)."""
    if k == 0:
        out.append((list(path), list(seq), nextc)); return
    last = path[-1]
    for c in range(D):
        if c >= 2 and c > nextc: break          # first appearance must be the next unused
        w = last ^ (1 << c)
        if w in forbid or w in path: continue
        # induced: w adjacent to no path vertex except last
        if any(bin(w ^ p).count("1") == 1 for p in path[:-1]): continue
        nc = nextc + 1 if (c >= 2 and c == nextc) else nextc
        path.append(w); seq.append(c)
        ext(path, forbid, k - 1, seq, nc, out)
        path.pop(); seq.pop()


def prefixes(KA, KB):
    res = []
    As = []
    ext([0, 1], set(), KA - 1, [], 2, As)
    for (pa, sa, nc) in As:
        Bs = []
        ext([0, 2], set(pa[1:]), KB - 1, list(sa), nc, Bs)
        for (pb, sb, _) in Bs:
            res.append((pa, pb))
    return res


def cubes(KA, KB):
    P = prefixes(KA, KB)
    return [(LA, pa, pb) for LA in LAS for (pa, pb) in P]


if __name__ == "__main__":
    cmd = sys.argv[1]; KA = int(sys.argv[2]); KB = int(sys.argv[3])
    C = cubes(KA, KB)
    if cmd == "list":
        print(len(C)); sys.exit()
    idx = int(sys.argv[4]); tl = float(sys.argv[5])
    LA, pa, pb = C[idx]
    cube = [('a', u, True) for u in pa[1:]] + [('b', u, True) for u in pb[1:]]
    t0 = time.time()
    st, q, it, nc = solve(N, LA, T - LA, tl, cube=cube, lex=False, log=lambda m: None)
    msg = (f"{KA}:{KB}:{idx} LA={LA} A={'.'.join(map(str, pa))} B={'.'.join(map(str, pb))} "
           f"{st} iters={it} cuts={nc} {time.time()-t0:.0f}s")
    if q:
        err = check(N, q)
        msg += f" edges={len(q)-1} check={'OK' if err is None else err}"
        if err is None and N == 9 and len(q) - 1 >= 192:
            msg += " FOUND192"
        msg += " : " + " ".join(map(str, q))
    print(msg, flush=True)
