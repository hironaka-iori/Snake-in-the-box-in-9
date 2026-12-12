"""Search completions of marked native subpaths, grouping placements by their two tips."""
from collections import Counter, defaultdict
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import argparse
import gzip
import json
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
M = HERE.parent
SOURCE = M / '331-rebuilding-the-longer-return'
LFILE = M / '336-removing-the-native-extension/next/paths-34.json.gz'
CENSUS = json.loads((SOURCE / 'census.json').read_bytes())
A, B = CENSUS['fixed']
SHORT, = json.loads(gzip.decompress((SOURCE / 'maximum-18.json.gz').read_bytes()))
LONG = json.loads(gzip.decompress(LFILE.read_bytes()))
MARKED = (A, B, SHORT)
N = [{v ^ (1 << i) for i in range(9)} for v in range(512)]


def parity(v):
    return v.bit_count() % 2


def verify(path):
    assert len(path) == len(set(path))
    assert all(0 <= v < 512 for v in path)
    for i, u in enumerate(path):
        for j in range(i + 1, len(path)):
            assert ((u ^ path[j]).bit_count() == 1) == (j == i + 1)


def enumerate_paths(sites, threshold):
    """Exhaust oriented induced paths and keep one orientation of each long path."""
    n = len(sites)
    nb = [sum(1 << j for j, w in enumerate(sites) if (v ^ w).bit_count() == 1)
          for v in sites]
    stack = [0] * n
    counts = [0] * n
    long = []

    def visit(u, remaining, k):
        counts[k] += 1
        stack[k] = u
        if k >= threshold and stack[0] < u:
            long.append(bytes(sites[stack[j]] for j in range(k+1)))
        options = remaining & nb[u]
        rest = remaining ^ options
        while options:
            bit = options & -options
            options ^= bit
            visit(bit.bit_length()-1, rest, k+1)
    for u in range(n):
        visit(u, ((1 << n)-1) ^ (1 << u), 0)
    return counts, long


def catalogue(length):
    if length == 34:
        return LONG
    region = sorted(CENSUS['regions'][1]['sites'])
    counts, paths = enumerate_paths(region, length)
    result = [p for p in paths if len(p) == length + 1]
    assert 2 * len(result) == counts[length]
    return result


def runs(i, paths=LONG, base=MARKED):
    common = base[i] if isinstance(base, dict) else base
    return (*common, paths[i])


def choices(i, paths=LONG, free=False, base=MARKED):
    """Core, eligible native additions, eligible opposite vertices."""
    native = runs(i, paths, base)
    core = set().union(*native)
    interior = set().union(*(p[1:-1] for p in native))
    saturated = interior if free else interior.union(*native[2:])
    extras = set(range(256)) - core - set.union(*(N[v] for v in saturated))
    opposite = {v + 256 for v in range(256) if v not in interior}
    return core, extras, opposite


def groups(paths=LONG):
    result = defaultdict(list)
    for i, path in enumerate(paths):
        result[path[0], path[-1]].append(i)
    return dict(sorted(result.items()))


class CNF:
    def __init__(self):
        self.n = 0
        self.clauses = []

    def var(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        self.clauses.append(lits)

    def dimacs(self):
        header = f'p cnf {self.n} {len(self.clauses)}\n'
        return (header + ''.join(' '.join(map(str, row)) + ' 0\n'
                                 for row in self.clauses)).encode()

    def totalizer(self, lits, cap, reverse=False):
        """Unary thresholds 1 through cap. Forward implications suffice for upper bounds."""
        if len(lits) < 2:
            return lits
        half = len(lits) // 2
        a = self.totalizer(lits[:half], cap, reverse)
        b = self.totalizer(lits[half:], cap, reverse)
        z = [self.var() for _ in range(min(cap, len(lits)))]
        for i in range(len(a) + 1):
            for j in range(min(len(b), cap - i) + 1):
                k = i + j
                if k:
                    self.add(*([-a[i-1]] if i else []),
                             *([-b[j-1]] if j else []), z[k-1])
                if reverse and k < len(z):
                    self.add(*a[i:i+1], *b[j:j+1], -z[k])
        return z

    def at_most(self, lits, k):
        if k < 0:
            self.add()
        elif k < len(lits):
            self.add(-self.totalizer(lits, k+1)[k])


def small_cycles(adj, limit):
    """Induced cycles up to limit, once per orientation pair."""
    def walk(path, blocked):
        first, last = path[0], path[-1]
        for v in sorted(adj[last]):
            if v <= first or v in path or v in blocked:
                continue
            if len(path) >= 2 and first in adj[v]:
                if path[1] < v:
                    yield path + [v]
            elif len(path) + 1 < limit:
                yield from walk(path + [v], blocked | (adj[last] if last != first else set()))

    for first in sorted(adj):
        yield from walk([first], set())


def encode(ids, target, limit=6, added=None, paths=LONG, free=False, base=MARKED):
    """Contract every native interior to a virtual edge between its tips."""
    native = runs(ids[0], paths, base)
    first = [(p[0], p[-1]) for p in native]
    fixed = set().union(*native)
    counts = Counter(map(parity, fixed))
    domains = []
    for i in ids:
        assert [(p[0], p[-1]) for p in runs(i, paths, base)] == first
        core, extras, opposite = choices(i, paths, free, base)
        assert Counter(map(parity, core)) == counts
        if added is not None:
            assert added <= extras
            extras = added
        domains.append(extras | opposite)
    required = sorted(added) if added is not None else []
    if not free:
        required.extend(v + 256 for pair in first[2:] for v in pair)
    return matrix(ids, domains, first, counts, target, limit, required)


def matrix(ids, domains, first, counts, target, limit=6, required=()):
    """Encode a union of domains with the same contracted path components."""
    tips = set().union(*first)
    possible = set.union(*domains)
    assert not (possible & tips)
    nodes = possible | tips
    adj = {v: N[v] & nodes for v in nodes}
    for u, v in first:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    f = CNF()
    x = {v: f.var() for v in sorted(nodes)}
    end = {v: f.var() for v in sorted(nodes)}
    sel = {i: f.var() for i in ids}
    f.add(*sel.values())
    for i, domain in zip(ids, domains):
        for v in sorted(possible - domain):
            f.add(-sel[i], -x[v])
    for v in sorted(tips):
        f.add(x[v])
    for v in required:
        f.add(x[v])
    for v in sorted(nodes):
        ns = [x[u] for u in sorted(adj[v])]
        f.add(-end[v], x[v])
        f.add(-x[v], *ns)
        for a, b, c in combinations(ns, 3):
            f.add(-x[v], -a, -b, -c)
        for a, b in combinations(ns, 2):
            f.add(-end[v], -a, -b)
        for a in ns:
            f.add(-x[v], end[v], *(b for b in ns if b != a))
    ends = f.totalizer(list(end.values()), 3, reverse=True)
    f.add(ends[1])
    f.add(-ends[2])
    for ring in small_cycles(adj, limit):
        f.add(*(-x[v] for v in ring))
    for q in (0, 1):
        omitted = [-x[v] for v in sorted(possible) if parity(v) == q]
        budget = counts[q] + len(omitted) - (target + 1) // 2
        if target % 2 == 0:
            has_end = f.var()
            for v in sorted(nodes):
                if parity(v) == q:
                    f.add(-end[v], has_end)
            omitted.append(has_end)
        f.at_most(omitted, budget)
    return f, x, sel, adj


def walk(chosen, adj):
    edges = {u: adj[u] & chosen for u in chosen}
    ends = sorted(u for u, ns in edges.items() if len(ns) == 1)
    assert len(ends) == 2 and all(len(ns) in (1, 2) for ns in edges.values())
    def follow(start):
        order = [start]
        while True:
            rest = sorted(edges[order[-1]] - set(order))
            if not rest:
                return order
            order.append(rest[0])
    order = follow(ends[0])
    assert order[-1] == ends[1]
    rest = chosen - set(order)
    if rest:
        cycle = follow(min(rest))
        assert cycle[-1] in edges[cycle[0]]
        return None, cycle
    return order, None


def run(cadical, data, check=True):
    args = [cadical, '--stats']
    if check:
        args += ['--check', '--checkproof=3']
    result = subprocess.run(args + ['-'], input=data, capture_output=True)
    out = result.stdout.decode()
    if result.returncode not in (10, 20):
        raise RuntimeError((result.returncode, result.stderr, out[-1000:]))
    conflicts, = re.findall(r'^c conflicts:\s+(\d+)', out, re.M)
    stats = dict(conflicts=int(conflicts))
    if result.returncode == 20:
        assert 's UNSATISFIABLE' in out
        if check:
            assert 'lrat checker statistics' in out and '[ checker statistics ]' in out
            lrat, drat = map(int, re.findall(r'^c checks:\s+(\d+)', out, re.M))
            assert lrat and drat
            stats.update(lrat=lrat, drat=drat)
        return None, stats
    assert 's SATISFIABLE' in out
    model = {int(lit) for line in out.splitlines() if line.startswith('v ')
             for lit in line[2:].split() if int(lit) > 0}
    return model, stats


def cut_cycle(f, x, adj, ring):
    assert len(ring) >= 3 and len(ring) == len(set(ring))
    assert all(u in adj[v] for u, v in zip(ring, ring[1:] + ring[:1]))
    f.add(*(-x[v] for v in ring))


def decide(ids, target, cadical, check=True, limit=6, added=None, paths=LONG,
           free=False, initial=(), base=MARKED):
    f, x, sel, adj = encode(ids, target, limit, added, paths, free, base)
    ends = [paths[ids[0]][0], paths[ids[0]][-1]]
    row = dict(tips=ends, placements=len(ids), target=target, cuts=[])
    for ring in initial:
        cut_cycle(f, x, adj, ring)
        row['cuts'].append(ring)
    while True:
        data = f.dimacs()
        model, stats = run(cadical, data, check)
        if model is None:
            row.update(status='UNSAT', variables=f.n, clauses=len(f.clauses),
                       sha256=sha256(data).hexdigest(), **stats)
            return row
        i = next(i for i in ids if sel[i] in model)
        chosen = {v for v, lit in x.items() if lit in model}
        _, ring = walk(chosen, adj)
        if ring:
            row['cuts'].append(ring)
            cut_cycle(f, x, adj, ring)
            continue
        core, extras, opposite = choices(i, paths, free, base)
        support = chosen | core
        assert support <= (core | extras | opposite)
        path, cycle = walk(support, N)
        assert not cycle and len(path) > target
        verify(path)
        row.update(status='SAT', path=path, index=i, length=len(path)-1)
        return row


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('cadical')
    parser.add_argument('target', type=int)
    parser.add_argument('--tips', nargs=2, type=int)
    parser.add_argument('--index', type=int)
    parser.add_argument('--added', nargs='*', type=int)
    parser.add_argument('--length', type=int, default=34, choices=range(30, 36))
    parser.add_argument('--free', action='store_true',
                        help='Allow native extensions and endpoints at all eight tips.')
    parser.add_argument('--limit', type=int, default=6)
    parser.add_argument('--quick', action='store_true')
    parser.add_argument('--shard', nargs=2, type=int, default=[0,1])
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    completed = set()
    paths = catalogue(args.length)
    scope = dict(length=args.length, free=args.free, added=args.added, limit=args.limit,
                 index=args.index, checked=not args.quick)
    if args.out and args.out.exists():
        for line in args.out.read_text().splitlines():
            row = json.loads(line)
            assert row['target'] == args.target and row['scope'] == scope
            completed.add(tuple(row['tips']))
    start, step = args.shard
    assert 0 <= start < step
    for n, (tips, ids) in enumerate(groups(paths).items()):
        if n % step != start or tips in completed:
            continue
        if args.tips and tips != tuple(args.tips):
            continue
        if args.index is not None:
            if args.index not in ids:
                continue
            ids = [args.index]
        t0 = time.monotonic()
        result = decide(ids, args.target, args.cadical, not args.quick, args.limit,
                        None if args.added is None else set(args.added), paths, args.free)
        result['scope'] = scope
        line = json.dumps(result, separators=(',', ':'))
        print(n, round(time.monotonic() - t0, 2), line, flush=True)
        if args.out:
            with args.out.open('a') as file:
                print(line, file=file)
