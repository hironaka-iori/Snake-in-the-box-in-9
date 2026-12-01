"""Verify a weighted upper bound using integer arithmetic and direct subset enumeration."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

from geometry import HERE, MILESTONES


def read(p):
    return json.loads(p.read_bytes())


@lru_cache(maxsize=1)
def sites():
    records = read(MILESTONES / "295-short-connectors/connectors.json")["classes"]
    core, = (r["path"] for r in records.values() if len(r["path"]) == 81 and
             r["occurrences"][0]["interior"] == [48])
    assert len(set(core)) == 81
    for i, v in enumerate(core):
        for j, w in enumerate(core[:i]):
            assert ((v ^ w).bit_count()==1) == (j == i-1)
    pins = set(core)
    hood = [{v ^ (1 << k) for k in range(9)} for v in range(512)]
    available = {v for v in range(512) if v not in pins and
                 (hood[v] & pins in (set(), {core[0]}, {core[-1]}))}
    reachable = hood[core[0]].union(hood[core[-1]]) & available
    pending = list(reachable)
    for v in pending:
        for w in (hood[v] & available)-reachable:
            pending.append(w)
            reachable.add(w)
    return pins, reachable, hood


def face_cap(mandatory, optional, hood):
    selected = list(optional)
    best = 0
    for mask in range(1, 1 << len(selected)):
        n = mask.bit_count()
        if n <= best:
            continue
        occupied = mandatory | {v for j,v in enumerate(selected) if mask & (1 << j)}
        active = {v: hood[v] & occupied for v in occupied}
        if any(len(ns)>2 for ns in active.values()):
            continue
        leaves = [v for v, ns in active.items() if len(ns)<=1]
        for v in leaves:
            for w in active.pop(v):
                if w in active:
                    active[w].discard(v)
                    if len(active[w]) == 1:
                        leaves.append(w)
        if not active:
            best=n
    return best


def weighted_cap(mandatory, weights, hood):
    # Add optional sites one at a time. Two occupied neighbours must belong
    # to distinct components; joining an existing component would close a cycle.
    nodes = sorted(weights, key=lambda v: -weights[v])
    suffix = [0]*(len(nodes)+1)
    for i in reversed(range(len(nodes))):
        suffix[i] = suffix[i+1]+weights[nodes[i]]
    chosen = set(mandatory)
    degree = {v:len(hood[v] & chosen) for v in chosen}
    best = 0
    def visit(i, score):
        nonlocal best
        if i == len(nodes):
            best = max(best,score)
            return
        if score+suffix[i] <= best:
            return
        v = nodes[i]
        adjacent = list(hood[v] & chosen)
        feasible = len(adjacent) <= 2 and all(degree[w]<2 for w in adjacent)
        if feasible and len(adjacent) == 2:
            start, target = adjacent
            seen = {start}
            todo = [start]
            for u in todo:
                fresh = (hood[u] & chosen)-seen
                seen.update(fresh)
                todo.extend(fresh)
            feasible = target not in seen
        if feasible:
            chosen.add(v)
            degree[v] = len(adjacent)
            for w in adjacent:
                degree[w] += 1
            visit(i+1,score+weights[v])
            for w in adjacent:
                degree[w] -= 1
            chosen.remove(v)
            del degree[v]
        visit(i+1,score)
    visit(0,0)
    return best


def row(spec, threshold, odd_edges=False):
    pins, outside, hood = sites()
    kind, *args = spec
    if kind == "face":
        base, axes = args
        assert len(set(axes)) == len(axes) == 4 and 0 <= base < 512
        assert all(0 <= j < 9 and not base & (1 << j) for j in axes)
        axe_mask = sum(1 << j for j in axes)
        face = {v for v in range(512) if v & ~axe_mask == base}
        local = face & outside
        return dict.fromkeys(local,1), face_cap(face & pins, local, hood)
    if kind == "support":
        base, axes, pairs = args
        assert len(set(axes))==len(axes) in (5,6) and 0 <= base < 512
        assert all(0 <= j < 9 and not base & (1 << j) for j in axes)
        axe_mask = sum(1 << j for j in axes)
        face = {v for v in range(512) if v & ~axe_mask == base}
        weights = dict(pairs)
        assert len(weights)==len(pairs) and set(weights) <= face & outside
        assert all(isinstance(w,int) and w>0 for w in weights.values())
        return weights, weighted_cap(face & pins,weights,hood)
    if kind in ("parity","odd-balance"):
        side, = args
        assert side in (-1,1)
        assert kind == "parity" or odd_edges
        signs = [side * (-1 if v.bit_count()%2 == 0 else 1) for v in range(512)]
        cap = (1 if kind == "parity" else 0)-sum(signs[v] for v in pins)
        return {v:signs[v] for v in outside}, cap
    if kind == "neighbour":
        v, = args
        assert v in outside
        coeff = {w:-1 for w in outside if w in hood[v]}
        coeff[v]=1-len(pins & hood[v])
        return coeff,0
    if kind == "endpoints":
        side, selected = args
        assert side == -1 or (odd_edges and side in (0,1))
        relevant = {v for v in pins | outside if side == -1 or v.bit_count()%2 == side}
        tips = {v for v in relevant & pins if len(hood[v] & pins) == 1}
        coeff = Counter({w:-len(hood[w] & tips) for w in outside})
        centres = set()
        for v, charged in selected:
            assert v not in centres and v in relevant & outside
            centres.add(v)
            assert len(charged)==len(set(charged)) and set(charged)<=hood[v] & outside
            coeff[v] += 2-len(hood[v]&pins)
            for w in hood[v] & outside:
                coeff[w if w in charged else v] -= 1
        return coeff,(2 if side == -1 else 1)-len(tips)
    if kind == "degree":
        v, ns = args
        assert v in outside|pins and len(set(ns)) == len(ns) and set(ns) <= hood[v] & outside
        coeff = dict.fromkeys(ns,1)
        limit = 2-len(hood[v] & pins)
        if v in outside:
            coeff[v] = len(ns)-limit
            return coeff,len(ns)
        return coeff,limit
    if kind == "forest":
        edges, root = args
        terms = {tuple(sorted(edge)) for edge in edges}
        assert len(terms) == len(edges) and all(u in outside and w in outside and w in hood[u] for u,w in terms)
        endpoints = {v for edge in terms for v in edge}
        assert root == -1 or root in endpoints
        coeff = {v: sum(v in edge for edge in terms)-1 for v in endpoints}
        if root == -1:
            for v in endpoints:
                coeff[v] += len(hood[v] & pins)
        else:
            coeff[root] += 1
        return coeff,len(edges)
    assert threshold == 192
    previous = MILESTONES / "296-escaping-inherited-prefixes"
    if kind == "mask":
        term, = args
        pattern = read(previous / "patterns192.json")["bridges"]["48"]["minimal"]
        assert set(term) <= outside and any(set(term) == set(r["left"]+r["right"]) for r in pattern)
        return dict.fromkeys(term,1), len(set(term))-1
    assert kind == "donor" and not args
    report = read(previous/"audit.json")["donor-loss-190.jsonl"]["by_bridge"]["48"]
    assert 12 in report["excluded"]
    source = read(MILESTONES/"295-short-connectors/arms-mixed-best.json")["by_start"]["88"]["path"]
    verts = set(source)
    assert len(verts) == 191 and pins <= verts <= pins|outside
    return dict.fromkeys(verts-pins,1), 191-13-len(pins)


def verify(file):
    record = read(file)
    den = record["denominator"]
    assert isinstance(den,int) and den>0 and record["threshold"] in (None,192)
    pins,outside,_ = sites()
    coverage = Counter()
    cost = 0
    counts = Counter()
    for coefficient,spec in record["multipliers"]:
        assert isinstance(coefficient,int) and coefficient>0
        terms,limit = row(spec,record["threshold"],record.get("odd_edges",False))
        assert set(terms) <= outside
        for v,a in terms.items():
            coverage[v] += coefficient*a
        cost += coefficient*limit
        counts[spec[0]] += 1
    residual = sum(max(0,den-coverage[v]) for v in outside)
    exact = cost+residual
    bound = len(pins)-1 + exact//den
    assert exact == record["optional_numerator"] and bound == record["edge_upper"]
    needs_threshold = any(k in counts for k in ("mask","donor"))
    global_bound = max(191,bound) if needs_threshold else bound
    if record.get("odd_edges",False):
        global_bound += global_bound % 2
    return dict(file=file.name,sha256=sha256(file.read_bytes()).hexdigest(), optional_sites=len(outside),
                rows=dict(counts),denominator=den,weighted_row_cost=cost,residual_singletons=residual,
                uses_threshold_exclusions=needs_threshold, odd_edges=record.get("odd_edges",False),
                verified_edge_upper=global_bound)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("file", nargs="?", default="bound.json")
    args = parser.parse_args()
    print(json.dumps(verify(HERE/Path(args.file)), indent=2))
