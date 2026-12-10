#!/usr/bin/env python3
"""Half-fixed exact assembly of Q9 snakes with k crossings (session D).

A Q9 snake S crossing the hyperplane x_a = c exactly k times splits into k+1 induced
paths alternating between the facets.  Projected to Q8 the side-s pieces form an induced
linear forest F0 and the other pieces an induced linear forest F1; V0 and V1 meet exactly
in the k crossing vertices (endpoints of pieces).  Q9 edges between facets join only
copies of the same Q8 vertex, so the whole snake is an induced path iff:
  * F1 is induced in Q8 (all squares etc.),
  * a Q8 vertex in V0 n V1 is a crossing, so it has F0-degree <= 1,
  * Q9 degrees are 1 or 2, exactly two Q9 vertices of degree 1, and no cycle.

This solver keeps F0 fixed (any number of pieces, any k) and decides EXACTLY whether a
facet-1 forest F1 exists with |V0|+|V1| >= target vertices, i.e. a snake with
target-1 edges.  k is not fixed in advance: it is |V0 n V1|, which the SAT solver picks.
Encoding: x_u (u in Q8 with F0-degree <= 1) for membership in V1, e_u for "u is a Q9
end", at-most-2/at-least-1(2) neighbour clauses, all Q8 squares forbidden statically,
exactly-two-ends by cardinality, |V1| >= T by an incremental totalizer.  Cycles (inside
facet 1, or alternating through F0 pieces) are found lazily and cut with a clause over the
x variables of the cycle (valid because F0 is fixed).  Incremental CaDiCaL 1.9.5.
"""
import sys, os, time, threading, itertools
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool

D8 = 8


def proj(v, a):
    return (v & ((1 << a) - 1)) | ((v >> (a + 1)) << a)


def unproj(u, a, side):
    lo = u & ((1 << a) - 1)
    hi = u >> a
    return lo | (side << a) | (hi << (a + 1))


def crossings(seq, a):
    return sum(1 for i in range(len(seq) - 1) if (seq[i] ^ seq[i + 1]) == 1 << a)


class HalfSolver:
    """F0 = set of Q8 vertices (an induced linear forest) on facet 0 (abstract)."""

    def __init__(self, V0):
        self.V0 = set(V0)
        V0 = self.V0
        self.d0 = {p: sum(1 for i in range(D8) if p ^ (1 << i) in V0) for p in V0}
        assert all(d <= 2 for d in self.d0.values()), "F0 not a linear forest"
        self.cand = [u for u in range(256) if u not in V0 or self.d0[u] <= 1]
        self.pool = IDPool()
        x = self.x = {u: self.pool.id(("x", u)) for u in self.cand}
        e = self.e = {u: self.pool.id(("e", u)) for u in self.cand}
        cl = []
        q = {u: (1 if u in V0 else 0) for u in self.cand}
        self.iso = [p for p in V0 if self.d0[p] == 0]
        for p in self.iso:
            cl.append([x[p]])
        for u in self.cand:
            nb = [x[u ^ (1 << i)] for i in range(D8) if (u ^ (1 << i)) in x]
            cl.append([-e[u], x[u]])
            maxdeg = 2 - q[u]
            # x_u -> at most maxdeg selected neighbours
            for comb in itertools.combinations(nb, maxdeg + 1):
                cl.append([-x[u]] + [-c for c in comb])
            # e_u -> at most (1-q) neighbours
            for comb in itertools.combinations(nb, 2 - q[u]):
                cl.append([-e[u]] + [-c for c in comb])
            # x_u & not e_u -> at least (2-q) neighbours
            need = 2 - q[u]
            if need == 1:
                cl.append([-x[u], e[u]] + nb)
            else:  # at least 2: for each neighbour w, OR of the others
                cl.append([-x[u], e[u]] + nb)
                for w in nb:
                    cl.append([-x[u], e[u], -w] + [c for c in nb if c != w])
            if q[u] == 0:
                # x_u -> at least 1 neighbour (covered by e/non-e split but add directly)
                cl.append([-x[u]] + nb)
        # squares
        for i in range(D8):
            for j in range(i + 1, D8):
                for u in range(256):
                    if u & ((1 << i) | (1 << j)):
                        continue
                    sq = [u, u | 1 << i, u | 1 << i | 1 << j, u | 1 << j]
                    if all(s in x for s in sq):
                        cl.append([-x[s] for s in sq])
        # ends: e_u (facet 1) + F0 degree-1 endpoints not in V1 + isolated F0 = 2
        endlits = [e[u] for u in self.cand] + [-x[p] for p in V0 if self.d0[p] == 1]
        niso = len(self.iso)
        assert niso <= 2
        card = CardEnc.equals(lits=endlits, bound=2 - niso, vpool=self.pool,
                              encoding=EncType.seqcounter)
        cl += card.clauses
        self.s = Cadical195(bootstrap_with=cl)
        # at-least via at-most on the negations: #(not x) <= ncand - T
        self.tot = ITotalizer(lits=[-x[u] for u in self.cand], ubound=len(self.cand),
                              top_id=self.pool.top)
        self.pool.occupy(self.pool.top + 1, self.tot.top_id)
        self.s.append_formula(self.tot.cnf.clauses)
        self.ncuts = 0

    def model_set(self):
        m = self.s.get_model()
        pos = set(l for l in m if l > 0)
        return [u for u in self.cand if self.x[u] in pos]

    def analyse(self, V1):
        """Build the Q9 graph (facet 0 = V0 at bit 8 = 0, facet 1 = V1). Return list of
        components as vertex lists in Q9 (bit 8 = facet) and whether each is a path."""
        V = [(p, 0) for p in self.V0] + [(u, 1) for u in V1]
        S = set(V)
        adj = {v: [] for v in V}
        for (u, f) in V:
            for i in range(D8):
                w = (u ^ (1 << i), f)
                if w in S:
                    adj[(u, f)].append(w)
            if (u, 1 - f) in S:
                adj[(u, f)].append((u, 1 - f))
        seen = set(); comps = []
        for v in V:
            if v in seen:
                continue
            st = [v]; seen.add(v); comp = []
            while st:
                a = st.pop(); comp.append(a)
                for b in adj[a]:
                    if b not in seen:
                        seen.add(b); st.append(b)
            ne = sum(len(adj[a]) for a in comp) // 2
            comps.append((comp, ne == len(comp) - 1))
        return comps, adj

    def path_order(self, comp, adj):
        ends = [v for v in comp if len(adj[v]) == 1]
        if not ends:
            return None
        order = [ends[0]]; prev = None
        while True:
            nxt = [w for w in adj[order[-1]] if w != prev]
            if not nxt:
                break
            prev = order[-1]; order.append(nxt[0])
        return order

    def add_mindiff(self, oldV1, d):
        """require at least d vertices of oldV1 (facet-1 Q8 set) to be dropped"""
        lits = [-self.x[u] for u in oldV1 if u in self.x]
        if d <= 0 or not lits:
            return
        c = CardEnc.atleast(lits=lits, bound=min(d, len(lits)), vpool=self.pool,
                            encoding=EncType.seqcounter)
        for cl in c.clauses:
            self.s.add_clause(cl)

    def solve(self, target_V1, tl, block=None):
        """Find V1 with |V1| >= target_V1 that makes a single path.  Returns
        ('SAT', order) / ('UNSAT', None) / ('TIMEOUT', None)."""
        t0 = time.time()
        k = len(self.cand) - target_V1
        assum = [-self.tot.rhs[k]] if 0 <= k < len(self.cand) else []
        while True:
            rem = tl - (time.time() - t0)
            if rem <= 0:
                return "TIMEOUT", None
            r = self.s.solve(assumptions=assum)  # CaDiCaL: no interrupt; use process timeouts
            if r is None:
                return "TIMEOUT", None
            if r is False:
                return "UNSAT", None
            V1 = self.model_set()
            comps, adj = self.analyse(V1)
            bad = [c for c, ok in comps if not ok]
            if not bad and len(comps) == 1:
                return "SAT", self.path_order(comps[0][0], adj)
            for c in bad:
                lits = [-self.x[u] for (u, f) in c if f == 1]
                self.s.add_clause(lits); self.ncuts += 1
            if not bad:
                # several path components cannot happen (exactly 2 ends); safety cut
                raise RuntimeError("multiple paths")


def to_q9(order, a, side0):
    return [unproj(u, a, side0 if f == 0 else 1 - side0) for (u, f) in order]


if __name__ == "__main__":
    import json, argparse
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                    "../../40-lower-bound-search/src"))
    from check import check
    ap = argparse.ArgumentParser()
    ap.add_argument("idx", type=int, help="bank index, or -1 with --snake")
    ap.add_argument("--snake", default=None, help="file with one vertex list")
    ap.add_argument("--mindiff", type=int, default=0)
    ap.add_argument("--out", default=None)
    ap.add_argument("axis", type=int)
    ap.add_argument("side", type=int)
    ap.add_argument("--extra", type=int, default=1, help="target edges = 191 + extra")
    ap.add_argument("--tl", type=float, default=120)
    A = ap.parse_args()
    bank = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                       "../../../work/bank9.json")))
    seq = bank[A.idx]["vertex_sequence"] if A.idx >= 0 else \
        [int(t) for t in open(A.snake).read().split(":")[-1].split()]
    V0 = [proj(v, A.axis) for v in seq if (v >> A.axis) & 1 == A.side]
    k = crossings(seq, A.axis)
    t = time.time()
    hs = HalfSolver(V0)
    tgt = 191 + A.extra + 1 - len(V0)
    if A.mindiff:
        hs.add_mindiff([proj(v, A.axis) for v in seq if (v >> A.axis) & 1 != A.side], A.mindiff)
    st, order = hs.solve(tgt, A.tl)
    print(f"idx={A.idx} axis={A.axis} side={A.side} k={k} |V0|={len(V0)} targetV1={tgt} "
          f"{st} cuts={hs.ncuts} t={time.time()-t:.1f}", flush=True)
    if order:
        q = to_q9(order, A.axis, A.side)
        err = check(9, q)
        print("edges", len(q) - 1, err, "k_new", crossings(q, A.axis))
        if err is None and A.out:
            open(A.out, "w").write("BEST %d : %s\n" % (len(q) - 1, " ".join(map(str, q))))
        if err is None and len(q) - 1 >= 192:
            p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "FOUND192.txt")
            open(p, "a").write("BEST %d : %s\n" % (len(q) - 1, " ".join(map(str, q))))
            print("FOUND192", " ".join(map(str, q)))
