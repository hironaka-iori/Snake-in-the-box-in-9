"""Regrow one arm interval, prioritising vertices in certified 192-edge exclusions."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import json
import random

from rebuild_gaps import BITS, FULL, HERE, NEAR, check_path, data, footprints, masks, reach, read, replacements, windows


def inherited(bridge):
    terms = sorted({frozenset(l+r) for group in masks()[bridge].values() for l, r in group},
                   key=lambda s: (len(s), sorted(s)))
    kept = []
    for term in terms:
        if not any(s <= term for s in kept):
            kept.append(term)
    return [(sum(BITS[v] for v in term), term) for term in kept]


def load_seeds(bridge, core, seeds):
    paths = list(seeds)
    for name in ("splice-arm.json", "splice-deep.json", "rebuild-gaps.json"):
        file = HERE / name
        if not file.exists():
            continue
        best = read(file)["bridges"][str(bridge)]["best"]
        paths.extend([best["path"]] if "path" in best else [v["path"] for v in best.values()])
    for file in sorted([*HERE.glob("gap-*.jsonl"), *HERE.glob("fold-*.jsonl")]):
        for row in map(json.loads, file.read_bytes().splitlines()):
            if row["bridge"] == bridge and not row["source"].startswith("archive-"):
                paths.extend(row[k]["path"] for k in ("best", "best_escaped") if row.get(k))
    aligned = set()
    for seq in paths:
        path = tuple(seq)
        for p in (path, path[::-1]):
            if core[0] in p:
                i = p.index(core[0])
                if p[i:i+len(core)] == core:
                    aligned.add(p)
    return aligned


def select(pool, core, width, rng):
    groups = defaultdict(list)
    for p, hits in pool.items():
        groups[min(len(hits), 2)].append(p)
    result = []
    for group in groups.values():
        rng.shuffle(group)
        group.sort(key=len, reverse=True)
        chosen = [group[0]]
        prefixes = set()
        for p in group:
            if len(p) < len(group[0])-5 or len(chosen) >= max(1, width-1):
                break
            i = p.index(core[0])
            mark = p[max(0, i-16):i] + p[i+len(core):i+len(core)+16]
            if mark not in prefixes:
                prefixes.add(mark)
                if p != chosen[0]:
                    chosen.append(p)
        for p in group:
            if len(chosen) >= width:
                break
            if p not in chosen:
                chosen.append(p)
        result.extend(chosen)
    return result


def directed_windows(p, core, violations, budget, rng):
    if not violations:
        return [(s, t, None) for s, t in windows(p, core, rng, budget)]
    positions = {v: i for i, v in enumerate(p)}
    frequency = Counter(v for term in violations for v in term)
    middle = positions[core[0]]
    last = middle + len(core)-1
    proposals = []
    for v, coverage in frequency.items():
        i = positions[v]
        low, high = (0, middle) if i < middle else (last, len(p)-1)
        for width in sorted({*range(2, 12), 14, 18, 24, 32, 48, high-low}):
            if width > high-low or width < 2:
                continue
            for s in range(max(low, i-width), min(i, high-width)+1):
                t = s+width
                if (s < i or i == 0) and (i < t or i == len(p)-1):
                    proposals.append((coverage, rng.random(), s, t, v))
    # Spend half the budget on omissions meeting the most violations and half on other positions.
    proposals.sort(key=lambda k: (-k[0], k[1]))
    first = proposals[:budget//2]
    rest = proposals[budget//2:]
    rng.shuffle(rest)
    return [(s, t, v) for _, _, s, t, v in (first + rest[:budget-len(first)])]


def short_detour(start, end, allowed):
    # The older bounded search skips a tree because its original route is unique.
    # Omitting an original vertex can instead leave a different unique route.
    available = allowed | BITS[start] | BITS[end]
    distances, _ = reach(end, available)
    if distances[start] < 0:
        return ()
    path = [start]
    while path[-1] != end:
        here = path[-1]
        path.append(next(v for v in NEAR[here] if distances[v] == distances[here]-1))
    return tuple(path)


def search(bridge, args):
    core, seeds, _ = data(bridge)
    seeds = load_seeds(bridge, core, seeds)
    terms = inherited(bridge)
    @lru_cache(maxsize=4096)
    def hits(path):
        mask = sum(BITS[v] for v in path)
        return tuple(term for bits, term in terms if bits & mask == bits)
    rng = random.Random(args.seed + bridge)
    pool = {p: hits(p) for p in sorted(seeds)}
    record = dict(best={}, generations=[], seed_paths=len(seeds), minimal_masks=len(terms))
    def save(p, violations):
        for k in (("all",) if violations else ("all", "escaped")):
            if k not in record["best"] or len(p)-1 > record["best"][k]["edges"]:
                check_path(p)
                i = p.index(core[0])
                assert p[i:i+len(core)] == core
                record["best"][k] = dict(edges=len(p)-1, path=p, arm_lengths=[i, len(p)-i-len(core)],
                                         contained_minimal_masks=len(violations))
    for p, h in pool.items():
        save(p, h)
    record["initial"] = dict(record["best"])
    for gen in range(args.generations):
        beam = select(pool, core, args.beam, rng)
        pool = {p: hits(p) for p in beam}
        stats = Counter()
        for p in beam:
            before, after = footprints(p)
            for s, t, forbidden in directed_windows(p, core, hits(p), args.windows, rng):
                anchored = 0 < s and t < len(p)-1
                original = p[s:t+1][::-1] if s == 0 else p[s:t+1]
                allowed = FULL & ~(before[s] | after[t+1])
                if forbidden is not None:
                    allowed &= ~BITS[forbidden]
                paths, visited, limited = replacements(original, allowed, anchored, args.nodes, args.extra, rng)
                if forbidden is not None and anchored and not paths:
                    route = short_detour(original[0], original[-1], allowed)
                    if len(original)-5 <= len(route) <= len(original)+args.extra and route:
                        paths.append(route)
                stats["windows"] += 1
                stats["directed_windows"] += forbidden is not None
                stats["visited"] += visited
                stats["truncated"] += limited
                rng.shuffle(paths)
                paths.sort(key=len, reverse=True)
                for segment in paths[:args.keep]:
                    if forbidden is not None:
                        assert forbidden not in segment
                    q = p[:s] + (segment[::-1] if s == 0 else segment) + p[t+1:]
                    if q not in pool:
                        pool[q] = hits(q)
                        save(q, pool[q])
                        stats["candidates"] += 1
                if len(pool) > 3500:
                    pool = {q: hits(q) for q in select(pool, core, args.beam*4, rng)}
        for w in record["best"].values():
            p = tuple(w["path"])
            pool[p] = hits(p)
        result = dict(generation=gen+1, **stats, best={k: w["edges"] for k, w in record["best"].items()})
        record["generations"].append(result)
        print(bridge, result, flush=True)
        if record["best"]["all"]["edges"] >= 192:
            break
    return record


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--generations", type=int, default=4)
    ap.add_argument("--windows", type=int, default=64)
    ap.add_argument("--nodes", type=int, default=160)
    ap.add_argument("--beam", type=int, default=4)
    ap.add_argument("--keep", type=int, default=8)
    ap.add_argument("--extra", type=int, default=8)
    ap.add_argument("--seed", type=int, default=2296)
    ap.add_argument("--output", default="rebuild-targeted.json")
    args = ap.parse_args()
    result = dict(settings=vars(args), bridges={})
    for b in (48, 305):
        result["bridges"][str(b)] = search(b, args)
        dest = HERE / args.output
        temp = dest.with_suffix(".pending")
        temp.write_text(json.dumps(result, separators=(",", ":")) + "\n", encoding="utf8")
        temp.replace(dest)
