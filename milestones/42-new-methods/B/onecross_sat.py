#!/usr/bin/env python3
"""Exact SAT test for one-crossing snakes in Q_n.

A snake in Q_n that uses coordinate n-1 exactly once is two induced paths A, B in Q_d
(d = n-1) that share one endpoint v and are otherwise vertex-disjoint (adjacency between
A and B inside Q_d is allowed: such vertices are at distance 2 in Q_n).  Its length is
|A| + |B| + 1 edges.

WLOG (vertex transitivity, coordinate permutations) v = 0, A starts 0 -> 1 (bit 0),
B starts 0 -> 2 (bit 1); the stabiliser left is Sym{2..d-1}, broken partially by
lex-leader constraints for adjacent transpositions (2 3), (3 4), ...  A/B swap is the
transposition (0 1) combined with swapping roles; we handle it by requiring |A| = LA
exactly with LA >= LB (caller chooses the LA cases).

Encoding: a_u, b_u membership; per-set degree constraints (endpoint var e_u gives deg 1,
otherwise deg 2), exactly one far endpoint per set, sequential-counter / totalizer
cardinality.  Cycles: every cycle of Q_d fully inside A (or B) is forbidden.  All 4-cycles
and induced 6-cycles of Q3 subcubes are added statically; other cycles are found lazily
(CEGAR, incremental CaDiCaL) when a model's A or B has a cycle component.

usage: onecross_sat.py n LA LBmin [timeout_s] [--fixA FILE] [--prefix k:bits]
prints SAT with full Q_n vertex list (checked) or UNSAT or TIMEOUT.
"""
import sys, time, itertools, argparse, threading, json, os
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../../40-lower-bound-search/src"))
from check import check  # noqa


def build(d, LA, LBmin, LBmax=None, lex=True, sixcyc=True, fixA=None, avoid=None):
    # fixA: vertex set of A (contains 0, path from 0), symmetry normalisation off
    V = 1 << d
    pool = IDPool()
    cls = []
    a = {u: pool.id(("a", u)) for u in range(1, V)}
    b = {u: pool.id(("b", u)) for u in range(1, V)}
    ea = {u: pool.id(("ea", u)) for u in range(1, V)}
    eb = {u: pool.id(("eb", u)) for u in range(1, V)}
    T = pool.id("TRUE")
    cls.append([T])
    nb = lambda u: [u ^ (1 << i) for i in range(d)]
    # vertex 0: in both; neighbours of 0: 1 in A, 2 in B, others in neither
    if fixA is None:
        cls += [[a[1]], [b[2]], [-a[2]], [-b[1]]]
        for i in range(2, d):
            cls += [[-a[1 << i]], [-b[1 << i]]]
    else:
        lex = False
        for X in (a, b):
            cls += CardEnc.equals(lits=[X[1 << i] for i in range(d)], bound=1, vpool=pool,
                                  encoding=EncType.pairwise).clauses
    if avoid:
        for u in avoid:
            cls += [[-a[u]], [-b[u]]]
    for u in range(1, V):
        cls.append([-a[u], -b[u]])
    for (X, E) in ((a, ea), (b, eb)):
        for u in range(1, V):
            # neighbour literals; vertex 0 counts as a constant True member
            lits = [X[w] if w else T for w in nb(u)]
            x, e = X[u], E[u]
            cls.append([-e, x])
            cls.append([-x] + lits)                       # deg >= 1
            for tri in itertools.combinations(lits, 3):   # deg <= 2
                cls.append([-x] + [-l for l in tri])
            for i in range(len(lits)):                     # not endpoint -> deg >= 2
                cls.append([-x, e] + lits[:i] + lits[i + 1:])
            for pr in itertools.combinations(lits, 2):     # endpoint -> deg <= 1
                cls.append([-e, -pr[0], -pr[1]])
        enc = CardEnc.equals(lits=[E[u] for u in range(1, V)], bound=1, vpool=pool,
                             encoding=EncType.seqcounter)
        cls += enc.clauses
    # cardinalities
    cls += CardEnc.equals(lits=[a[u] for u in range(1, V)], bound=LA, vpool=pool,
                          encoding=EncType.totalizer).clauses
    cls += CardEnc.atleast(lits=[b[u] for u in range(1, V)], bound=LBmin, vpool=pool,
                           encoding=EncType.totalizer).clauses
    if LBmax is not None:
        cls += CardEnc.atmost(lits=[b[u] for u in range(1, V)], bound=LBmax, vpool=pool,
                              encoding=EncType.totalizer).clauses
    # static cycle cuts: squares and Q3 6-cycles
    def lit(X, u):
        return X[u] if u else T
    cyc = []
    for i, j in itertools.combinations(range(d), 2):
        m = (1 << i) | (1 << j)
        for u in range(V):
            if u & m == 0:
                cyc.append([u, u | 1 << i, u | m, u | 1 << j])
    if sixcyc:
        for i, j, k in itertools.combinations(range(d), 3):
            m = (1 << i) | (1 << j) | (1 << k)
            for u in range(V):
                if u & m == 0:
                    sub = [u | (x & 1) << i | ((x >> 1) & 1) << j | ((x >> 2) & 1) << k for x in range(8)]
                    for p in range(4):  # antipodal pair (p, 7-p) removed
                        cyc.append([sub[x] for x in range(8) if x not in (p, 7 - p)])
    for c in cyc:
        for X in (a, b):
            cl = [-lit(X, u) for u in c]
            if -T in cl:
                cl = [l for l in cl if l != -T]
            cls.append(cl)
    # lex-leader for transpositions (i i+1), i = 2..d-2, on interleaved (a_u, b_u)
    if lex:
        for i in range(2, d - 1):
            def sig(u):
                bi, bj = (u >> i) & 1, (u >> (i + 1)) & 1
                if bi == bj: return u
                return u ^ (1 << i) ^ (1 << (i + 1))
            xs, ys = [], []
            for u in range(1, V):
                su = sig(u)
                if su > u:
                    xs += [a[u], b[u]]; ys += [a[su], b[su]]
            # X <=lex Y
            eq = T
            for k in range(len(xs)):
                x, y = xs[k], ys[k]
                cls.append([-eq, -x, y])
                nxt = pool.id(("lexeq", i, k))
                cls.append([-eq, x, y, nxt])
                cls.append([-eq, -x, -y, nxt])
                eq = nxt
    if fixA is not None:
        S = set(fixA)
        for u in range(1, V):
            cls.append([a[u]] if u in S else [-a[u]])
    return pool, cls, a, b


def components(S, d):
    S = set(S); seen = set(); comps = []
    for s in S:
        if s in seen: continue
        st = [s]; seen.add(s); comp = []
        while st:
            u = st.pop(); comp.append(u)
            for i in range(d):
                w = u ^ (1 << i)
                if w in S and w not in seen:
                    seen.add(w); st.append(w)
        comps.append(comp)
    return comps


def order_path(S, start, d):
    S = set(S); out = [start]; prev = None
    while True:
        nx = [w for w in (out[-1] ^ (1 << i) for i in range(d)) if w in S and w != prev]
        if not nx: break
        prev = out[-1]; out.append(nx[0])
        if len(out) > len(S): break
    return out


def solve(n, LA, LBmin, tl, LBmax=None, fixA=None, assumptions_extra=None, log=print, **kw):
    d = n - 1
    t0 = time.time()
    pool, cls, a, b = build(d, LA, LBmin, LBmax=LBmax, fixA=fixA, **kw)
    s = Cadical195(bootstrap_with=cls)
    log(f"n={n} LA={LA} LB>={LBmin} vars={pool.top} clauses={len(cls)} build {time.time()-t0:.1f}s")
    timer = threading.Timer(max(1, tl - (time.time() - t0)), s.interrupt)
    timer.start()
    it = 0; ncuts = 0
    assum = assumptions_extra or []
    try:
        while True:
            it += 1
            r = s.solve_limited(assumptions=assum, expect_interrupt=True)
            if r is None:
                return "TIMEOUT", None, it, ncuts
            if r is False:
                return "UNSAT", None, it, ncuts
            model = set(l for l in s.get_model() if l > 0)
            A = [0] + [u for u in a if a[u] in model]
            B = [0] + [u for u in b if b[u] in model]
            added = 0
            for X, Sset in ((a, A), (b, B)):
                for comp in components(Sset, d):
                    if 0 in comp: continue
                    # cycle component (all degree 2): forbid it in both sets
                    for Y in (a, b):
                        s.add_clause([-Y[u] for u in comp]); added += 1
            ncuts += added
            if not added:
                pa = order_path(A, 0, d); pb = order_path(B, 0, d)
                assert len(pa) == len(A) and len(pb) == len(B), "not a path"
                q = [u for u in pa[::-1]] + [u | (1 << d) for u in pb]
                return "SAT", q, it, ncuts
    finally:
        timer.cancel()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int); ap.add_argument("LA", type=int); ap.add_argument("LBmin", type=int)
    ap.add_argument("tl", type=float, nargs="?", default=600)
    ap.add_argument("--LBmax", type=int)
    ap.add_argument("--nolex", action="store_true")
    a_ = ap.parse_args()
    t0 = time.time()
    st, q, it, nc = solve(a_.n, a_.LA, a_.LBmin, a_.tl, LBmax=a_.LBmax, lex=not a_.nolex)
    msg = f"RESULT n={a_.n} LA={a_.LA} LB>={a_.LBmin} {st} iters={it} cuts={nc} time={time.time()-t0:.1f}s"
    if q:
        err = check(a_.n, q)
        msg += f" edges={len(q)-1} check={'OK' if err is None else err} : " + " ".join(map(str, q))
    print(msg, flush=True)
