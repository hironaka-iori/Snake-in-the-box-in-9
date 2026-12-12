# Snapshot of milestones/42-new-methods/J/repair.py (worker J), reused as K's SAT assembly engine.
# Only change: candidates with > 2 fixed neighbours are forbidden in the free-end branch (crash fix).
#!/usr/bin/env python3
"""Multi-window SAT repair for snakes (induced paths) in Q_n.

Model ("set" encoding, no positions): the snake's vertices outside the freed
windows are FIXED. Free variable y[v] for every candidate vertex v (not fixed,
and adjacent to no fixed vertex other than the fixed window ends).
Constraints: every used free vertex has exactly 2 used neighbours (fixed window
ends count as used), except at a free snake end (head/tail window), where exactly
one used free vertex has degree 1; every fixed window end has exactly one used
free neighbour. Because degrees are counted in the induced graph, the result is
an induced linear forest + cycles; cycles and wrong pairings are removed lazily
by blocking clauses (OR of not-y over the free vertices of a bad component,
valid because the subgraph induced by those vertices is the same in any
model that uses them all). A window may change length freely, so all
lengths are covered at once; freeing a larger window relaxes a smaller one.
"""
import sys, itertools, threading, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def neighbours(v, n):
    return [v ^ (1 << i) for i in range(n)]

def is_snake(n, seq):
    s = set(seq)
    if len(s) != len(seq): return False
    pos = {v: i for i, v in enumerate(seq)}
    for i, v in enumerate(seq):
        for u in neighbours(v, n):
            j = pos.get(u)
            if j is not None and abs(i - j) != 1: return False
        if i and bin(v ^ seq[i-1]).count('1') != 1: return False
    return True

def repair(n, seq, windows, target_edges, solver_name='glucose4',
           time_budget=None, max_iter=2000, balance=False):
    """windows: list of (a, b) vertex indices, a < b, disjoint, sorted.
    Interior seq[a+1:b] is freed. a = -1 means free head (seq[0:b] freed, b is
    the fixed boundary); b = len(seq) means free tail. Returns (status, newseq)."""
    N = len(seq)
    windows = sorted(windows)
    fixed_idx = set(range(N))
    for a, b in windows:
        for i in range(a + 1, b): fixed_idx.discard(i)
    F = {seq[i] for i in fixed_idx}
    # window ends (fixed vertices needing one free neighbour)
    ends = []  # (vertex, index)
    free_ends = 0
    for a, b in windows:
        if a >= 0: ends.append(seq[a])
        else: free_ends += 1
        if b < N: ends.append(seq[b])
        else: free_ends += 1
    endset = set(ends)
    # candidates
    cand = []
    for v in range(1 << n):
        if v in F: continue
        fn = [u for u in neighbours(v, n) if u in F]
        if all(u in endset for u in fn):
            cand.append(v)
    var = {v: i + 1 for i, v in enumerate(cand)}
    top = len(cand)
    cl = []
    evar = {}
    if free_ends:
        for v in cand:
            top += 1; evar[v] = top
            cl.append([-evar[v], var[v]])
        # exactly free_ends endpoint markers
        enc = CardEnc.equals([evar[v] for v in cand], bound=free_ends, top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv); cl += enc.clauses
    def card_guarded(lits, k, guards, mode):
        # guards: list of literals; constraint applies when all guards true
        g = [-x for x in guards]
        nl = len(lits)
        if mode in ('le', 'eq'):
            if k < nl:
                for comb in itertools.combinations(lits, k + 1):
                    cl.append(g + [-x for x in comb])
        if mode in ('ge', 'eq'):
            if k > nl:
                cl.append(g); return
            if k >= 1:
                for comb in itertools.combinations(lits, nl - k + 1):
                    cl.append(g + list(comb))
    for v in cand:
        fixed_nb = sum(1 for u in neighbours(v, n) if u in F)
        lits = [var[u] for u in neighbours(v, n) if u in var]
        if free_ends:
            if fixed_nb > 2:  # K patch: such a vertex would have degree >= 3
                cl.append([-var[v]]); continue
            card_guarded(lits, 2 - fixed_nb, [var[v], -evar[v]], 'eq')
            if fixed_nb >= 2: cl.append([-evar[v]])  # degree would be >=2
            else: card_guarded(lits, 1 - fixed_nb, [var[v], evar[v]], 'eq')
        else:
            if fixed_nb > 2: cl.append([-var[v]])
            else: card_guarded(lits, 2 - fixed_nb, [var[v]], 'eq')
    for e in ends:
        lits = [var[u] for u in neighbours(e, n) if u in var]
        mult = ends.count(e)
        if mult > 1: return ('BAD', None)
        if not lits: return ('UNSAT', None)
        card_guarded(lits, 1, [], 'eq')
    need = target_edges + 1 - len(F)
    if need > len(cand): return ('UNSAT', None)
    enc = CardEnc.atleast([var[v] for v in cand], bound=need, top_id=top, encoding=EncType.seqcounter)
    top = max(top, enc.nv); cl += enc.clauses
    t_start = time.time()
    if balance:
        # bipartite balance: sum_{even} y - sum_{odd} y in [lo, hi]
        par = lambda v: bin(v).count('1') & 1
        lo = hi = 0
        for a, b in windows:
            if a >= 0 and b < N:
                sa, sb = par(seq[a]), par(seq[b])
                if sa == sb:
                    c = 1 if sa == 1 else -1  # interior has one extra of colour opposite to s
                    lo += c; hi += c
            else:
                e = seq[b] if a < 0 else seq[a]
                c = 1 if par(e) == 1 else -1
                lo += min(0, c); hi += max(0, c)
        odd = [var[v] for v in cand if par(v)]
        lits = [var[v] for v in cand if not par(v)] + [-x for x in odd]
        # sum lits = diff + len(odd)
        for bound, kind in ((lo + len(odd), 'atleast'), (hi + len(odd), 'atmost')):
            if bound < 0 or bound > len(lits):
                if (kind == 'atleast' and bound > len(lits)) or (kind == 'atmost' and bound < 0):
                    return ('UNSAT', None)
                continue
            f = CardEnc.atleast if kind == 'atleast' else CardEnc.atmost
            enc = f(lits, bound=bound, top_id=top, encoding=EncType.kmtotalizer if False else EncType.totalizer)
            top = max(top, enc.nv); cl += enc.clauses
    s = Solver(name=solver_name, bootstrap_with=cl)
    it = 0
    try:
        while True:
            it += 1
            if it > max_iter: return ('GIVEUP', None)
            if time_budget is None:
                r = s.solve()
            else:
                rem = time_budget - (time.time() - t_start)
                if rem <= 0: return ('TIMEOUT', None)
                tm = threading.Timer(rem, s.interrupt); tm.start()
                r = s.solve_limited(expect_interrupt=True)
                tm.cancel()
                if r is None: return ('TIMEOUT', None)
            if not r: return ('UNSAT', None)
            m = s.get_model()
            used = {v for v in cand if m[var[v] - 1] > 0}
            allv = F | used
            # components of induced graph
            seen = set(); comps = []
            for v in allv:
                if v in seen: continue
                stack = [v]; comp = []; seen.add(v)
                while stack:
                    x = stack.pop(); comp.append(x)
                    for u in neighbours(x, n):
                        if u in allv and u not in seen:
                            seen.add(u); stack.append(u)
                comps.append(comp)
            if len(comps) == 1:
                # it is a path (degrees checked by SAT except fixed interior); order it
                deg = {v: sum(1 for u in neighbours(v, n) if u in allv) for v in allv}
                st = [v for v in allv if deg[v] == 1]
                if len(st) == 2 and all(d <= 2 for d in deg.values()):
                    path = [st[0]]; prev = None
                    while len(path) < len(allv):
                        x = path[-1]
                        nx = [u for u in neighbours(x, n) if u in allv and u != prev]
                        prev = x; path.append(nx[0])
                    if is_snake(n, path) and len(path) - 1 >= target_edges:
                        return ('SAT', path)
                comps_bad = [comps[0]]
            else:
                comps_bad = comps
            added = False
            for comp in comps_bad:
                cs = set(comp)
                deg1 = [v for v in comp if sum(1 for u in neighbours(v, n) if u in cs) < 2]
                if deg1 and len(comps) > 1: continue  # a path: may be part of a valid solution
                fr = [var[v] for v in comp if v in var]
                if fr:
                    s.add_clause([-x for x in fr]); added = True
            if not added: return ('BAD', None)
    finally:
        s.delete()
