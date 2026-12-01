"""Valid linear bounds on vertices outside the fixed middle through 48."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MILESTONES = HERE.parent.parent
NEAR = tuple({v ^ (1 << i) for i in range(9)} for v in range(512))
N4 = tuple(sum(1 << (v ^ (1 << i)) for i in range(4)) for v in range(16))


@lru_cache(maxsize=1)
def geometry():
    cases = json.loads((MILESTONES / "295-short-connectors/connectors.json").read_bytes())["classes"]
    core, = (c["path"] for c in cases.values() if any(o["pair"] == "88-forward-reverse" and
             o["interior"] == [48] for o in c["occurrences"]))
    pins = set(core)
    assert len(pins) == len(core) == 81
    for i, v in enumerate(core):
        assert NEAR[v] & pins == set(core[max(0, i-1):i] + core[i+1:i+2])
    tips = {core[0], core[-1]}
    outside = {v for v in range(512) if v not in pins and
               (not NEAR[v] & pins or len(NEAR[v] & pins) == 1 and NEAR[v] & tips)}
    seen = {v for v in outside if NEAR[v] & tips}
    todo = list(seen)
    for v in todo:
        new = (NEAR[v] & outside) - seen
        seen.update(new)
        todo.extend(new)
    return pins, seen


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def forest(mask):
    todo = mask
    while todo:
        active = todo & -todo
        component = active
        leaf = False
        while active:
            bit = active & -active
            active ^= bit
            ns = N4[bit.bit_length()-1] & mask
            if ns.bit_count() > 2:
                return False
            leaf |= ns.bit_count() < 2
            fresh = ns & ~component
            component |= fresh
            active |= fresh
        if not leaf:
            return False
        todo ^= component
    return True


@lru_cache(maxsize=65536)
def capacity(optional, pins):
    sub = optional
    best = 0
    while sub:
        n = sub.bit_count()
        if n > best and forest(sub | pins):
            best = n
        sub = (sub-1) & optional
    return best


def face(base, axes):
    vs = [base]
    for i in axes:
        vs += [v ^ (1 << i) for v in vs]
    return vs


def expression(spec):
    pins, outside = geometry()
    kind, *data = spec
    if kind == "face":
        base, axes = data
        assert len(set(axes)) == len(axes) == 4 and all(0 <= a < 9 and not base & (1 << a) for a in axes)
        vs = face(base, axes)
        opt = sum(1 << i for i, v in enumerate(vs) if v in outside)
        fixed = sum(1 << i for i, v in enumerate(vs) if v in pins)
        return {vs[i]: 1 for i in positions(opt)}, capacity(opt, fixed)
    if kind == "degree":
        v, neighbours = data
        others = set(neighbours)
        assert v in pins | outside and others <= (NEAR[v] & outside)
        old = len(NEAR[v] & pins)
        row = dict.fromkeys(others, 1)
        if v in pins:
            return row, 2-old
        row[v] = len(others)+old-2
        return row, len(others)
    if kind == "parity":
        sign, = data
        assert sign in (-1, 1)
        def parity(v):
            return sign * (1 if v.bit_count() % 2 else -1)
        return {v: parity(v) for v in outside}, 1-sum(map(parity, pins))
    if kind == "odd-balance":
        side, = data
        row, cap = expression(["parity",side])
        return row, cap-1
    if kind == "neighbour":
        v, = data
        assert v in outside
        row = dict.fromkeys(NEAR[v] & outside,-1)
        row[v] = 1-len(NEAR[v] & pins)
        return row,0
    if kind == "endpoints":
        side, selected = data
        assert side in (-1,0,1)
        tips = [v for v in pins if len(NEAR[v] & pins) == 1 and (side == -1 or v.bit_count()%2 == side)]
        row = Counter()
        for tip in tips:
            row.subtract(NEAR[tip] & outside)
        centres = set()
        for v, charged in selected:
            ns = NEAR[v] & outside
            assert v not in centres and v in outside and set(charged) <= ns
            assert side == -1 or v.bit_count()%2 == side
            centres.add(v)
            row[v] += 2-len(NEAR[v] & pins)-len(ns-set(charged))
            row.subtract(charged)
        return dict(row), (2 if side == -1 else 1)-len(tips)
    if kind == "donor":
        return donor_inequality()
    if kind == "forest":
        edges, root = data
        edges = [tuple(e) for e in edges]
        assert len({frozenset(e) for e in edges}) == len(edges)
        sites = set(v for e in edges for v in e)
        assert sites <= outside and all(v in NEAR[u] for u, v in edges)
        if root == -1:
            row = {v: len(NEAR[v] & pins)-1 for v in sites}
        else:
            assert root in sites
            row = dict.fromkeys(sites, -1)
            row[root] += 1
        for u, v in edges:
            row[u] += 1
            row[v] += 1
        return row, len(edges)
    if kind == "mask":
        tail, = data
        sites = frozenset(tail)
        assert sites in forbidden() and sites <= outside
        return dict.fromkeys(sites, 1), len(sites)-1
    raise ValueError(kind)


@lru_cache(maxsize=1)
def forbidden():
    previous = MILESTONES / "296-escaping-inherited-prefixes"
    pattern = json.loads((previous / "patterns192.json").read_bytes())["bridges"]["48"]["minimal"]
    return {frozenset(t["left"]+t["right"]) for t in pattern}


@lru_cache(maxsize=1)
def donor_inequality():
    source = json.loads((MILESTONES / "295-short-connectors/arms-mixed-best.json").read_bytes())["by_start"]["88"]["path"]
    pins, outside = geometry()
    assert len(source) == 191 and pins <= set(source)
    # Round 296 excluded at most 12 omitted vertices from the aligned 190-153 donor.
    assert set(source) <= outside | pins
    return dict.fromkeys(set(source)-pins, 1), 191-13-len(pins)


def candidates(include_threshold):
    pins, outside = geometry()
    for axes in combinations(range(9), 4):
        active = sum(1 << i for i in axes)
        for base in range(512):
            if not base & active:
                yield ["face", base, axes]
    for v in sorted(pins | outside):
        others = sorted(NEAR[v] & outside)
        need = 3-len(NEAR[v] & pins)
        if v in pins:
            if len(others) >= need:
                yield ["degree", v, others]
        else:
            for size in range(need, len(others)+1):
                for selected in combinations(others, size):
                    yield ["degree", v, selected]
    for sign in (-1, 1):
        yield ["parity", sign]
    if include_threshold:
        yield ["donor"]
        for term in sorted(forbidden(), key=lambda s: (len(s), sorted(s))):
            if term <= outside:
                yield ["mask", sorted(term)]
