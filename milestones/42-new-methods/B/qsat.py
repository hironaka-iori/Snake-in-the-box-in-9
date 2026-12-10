#!/usr/bin/env python3
"""General exact snake model in Q_n with partial fixing, lazy cycle cuts, incremental CaDiCaL.

Variables s_u (u in Q_n).  Constraints: each chosen vertex has 1 or 2 chosen neighbours,
exactly 2 if it is not an endpoint; exactly two endpoints; >= L+1 chosen vertices; every
4-cycle and every Q3 6-cycle is not fully chosen (static); every cycle component found in a
model is forbidden (lazy).  With exactly two degree-1 vertices and no cycle components the
chosen set induces a single path = a snake with >= L edges.

solve(n, L, fixed={u: bool}, tl) -> (status, path, iters, cuts)
"""
import sys, os, time, itertools, threading
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../../40-lower-bound-search/src"))
from check import check  # noqa

_static = {}


def static_cycles(n):
    if n in _static: return _static[n]
    V = 1 << n; cyc = []
    for i, j in itertools.combinations(range(n), 2):
        m = (1 << i) | (1 << j)
        for u in range(V):
            if u & m == 0:
                cyc.append((u, u | 1 << i, u | m, u | 1 << j))
    for i, j, k in itertools.combinations(range(n), 3):
        m = (1 << i) | (1 << j) | (1 << k)
        for u in range(V):
            if u & m == 0:
                sub = [u | (x & 1) << i | ((x >> 1) & 1) << j | ((x >> 2) & 1) << k for x in range(8)]
                for p in range(4):
                    cyc.append(tuple(sub[x] for x in range(8) if x not in (p, 7 - p)))
    _static[n] = cyc
    return cyc


def build(n, L, fixed, extra=None, Lmax=None):
    V = 1 << n
    pool = IDPool()
    s = {u: pool.id(("s", u)) for u in range(V)}
    e = {u: pool.id(("e", u)) for u in range(V)}
    cls = []
    for u, val in fixed.items():
        cls.append([s[u]] if val else [-s[u]])
    for u in range(V):
        if fixed.get(u) is False:
            cls.append([-e[u]]); continue
        lits = [s[u ^ (1 << i)] for i in range(n)]
        x, ee = s[u], e[u]
        cls.append([-ee, x])
        cls.append([-x] + lits)
        for tri in itertools.combinations(lits, 3):
            cls.append([-x] + [-l for l in tri])
        for i in range(n):
            cls.append([-x, ee] + lits[:i] + lits[i + 1:])
        for pr in itertools.combinations(lits, 2):
            cls.append([-ee, -pr[0], -pr[1]])
    cand = [u for u in range(V) if fixed.get(u) is not False]
    cls += CardEnc.equals(lits=[e[u] for u in cand], bound=2, vpool=pool,
                          encoding=EncType.seqcounter).clauses
    free = [s[u] for u in cand if u not in fixed]
    nfix = sum(1 for v in fixed.values() if v)
    need = L + 1 - nfix
    if need > 0:
        cls += CardEnc.atleast(lits=free, bound=need, vpool=pool, encoding=EncType.totalizer).clauses
    if Lmax is not None:
        cls += CardEnc.atmost(lits=free, bound=Lmax + 1 - nfix, vpool=pool, encoding=EncType.totalizer).clauses
    for c in static_cycles(n):
        if any(fixed.get(u) is False for u in c): continue
        cl = [-s[u] for u in c if u not in fixed]
        if not cl:
            continue  # fully fixed cycle: caller's problem
        cls.append(cl)
    if extra:
        cls += extra(pool, s)
    return pool, cls, s


def components(S, n):
    S = set(S); seen = set(); comps = []
    for x in S:
        if x in seen: continue
        st = [x]; seen.add(x); comp = []
        while st:
            u = st.pop(); comp.append(u)
            for i in range(n):
                w = u ^ (1 << i)
                if w in S and w not in seen:
                    seen.add(w); st.append(w)
        comps.append(comp)
    return comps


def order(S, n):
    S = set(S)
    ends = [u for u in S if sum((u ^ (1 << i)) in S for i in range(n)) == 1]
    out = [min(ends)]; prev = None
    while True:
        nx = [w for w in (out[-1] ^ (1 << i) for i in range(n)) if w in S and w != prev]
        if not nx: break
        prev = out[-1]; out.append(nx[0])
        if len(out) > len(S): break
    return out


def solve(n, L, fixed, tl, extra=None, log=None, Lmax=None):
    t0 = time.time()
    pool, cls, s = build(n, L, fixed, extra, Lmax=Lmax)
    S = Cadical195(bootstrap_with=cls)
    if log: log(f"vars={pool.top} clauses={len(cls)} fixed={len(fixed)} build={time.time()-t0:.1f}s")
    timer = threading.Timer(max(1.0, tl - (time.time() - t0)), S.interrupt)
    timer.start()
    it = cuts = 0
    try:
        while True:
            it += 1
            r = S.solve_limited(expect_interrupt=True)
            if r is None: return "TIMEOUT", None, it, cuts
            if r is False: return "UNSAT", None, it, cuts
            m = S.get_model()
            ch = [u for u in s if m[s[u] - 1] > 0]
            comps = components(ch, n)
            if len(comps) == 1:
                p = order(ch, n)
                assert len(p) == len(ch)
                return "SAT", p, it, cuts
            for c in comps:
                if all(sum((u ^ (1 << i)) in set(c) for i in range(n)) == 2 for u in c):
                    cl = [-s[u] for u in c if u not in fixed]
                    S.add_clause(cl); cuts += 1
    finally:
        timer.cancel(); S.delete()
