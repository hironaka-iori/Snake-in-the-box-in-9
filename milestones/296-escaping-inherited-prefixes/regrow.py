"""Rebuild both arms using segment isometries, tip regrowth and recombination."""
import argparse
import json
import random
from itertools import combinations

from escape import HERE, PREV, archives, bridges, closure, read

BIT = tuple(1 << v for v in range(512))
NEIGHBOURS = tuple(tuple(v ^ (1 << d) for d in range(9)) for v in range(512))
HOOD = tuple(BIT[v] | sum(BIT[w] for w in NEIGHBOURS[v]) for v in range(512))
# Swapping two axes changes just those vertices where the two bits differ.
SWAPS = tuple(tuple((1 << i | 1 << j) if ((v >> i) ^ (v >> j)) & 1 else 0
                    for v in range(512)) for i, j in combinations(range(9), 2))


def blocked(vertices):
    result = 0
    for v in vertices:
        result |= HOOD[v]
    return result


def prefixes(bridge, side):
    excluded = set()
    for catalogue, decisions in archives().values():
        for key, item in catalogue.items():
            if decisions[key]["status"] in ("excluded", "capacity"):
                excluded.update(tuple(e["tail"]) for e in item["examples"]
                                if e["bridge"] == bridge and e["side"] == side)
    return excluded


def escaped(arm, exclusions):
    return arm[1:9] not in exclusions and arm[1:17] not in exclusions


def seeds(core):
    donor = read(PREV / "arms-mixed-best.json")["by_start"]["88"]["path"]
    repairs = [r["path"] for r in map(json.loads, (PREV / "repair.jsonl").read_bytes().splitlines())
               if r["status"] == "witness" and r["length"] == 185]
    result = [set(), set()]
    for path in [donor, *repairs]:
        for q in (path, path[::-1]):
            i = q.index(core[0]) if core[0] in q else -1
            if i < 0 or q[i + len(core) - 1:i + len(core)] != [core[-1]]:
                continue
            # The two middle paths agree everywhere except at their bridge.
            if sum(a != b for a, b in zip(q[i:i + len(core)], core)) > 1:
                continue
            for side, arm in enumerate((q[:i+1][::-1], q[i + len(core)-1:])):
                fixed = core if side else core[::-1]
                unavailable = blocked(fixed[:-1])
                for j in range(1, len(arm)):
                    if BIT[arm[j]] & unavailable:
                        arm = arm[:j]
                        break
                    unavailable |= HOOD[arm[j-1]]
                result[side].add(tuple(arm))
    return result


def mutations(arm, fixed, rng, first):
    """Exchange axes on one segment. Its outer endpoint must either stay fixed or be free."""
    n = len(arm)
    left = [fixed]
    for v in arm[:-1]:
        left.append(left[-1] | HOOD[v])
    right = [0] * n
    for i in range(n-2, -1, -1):
        right[i] = right[i+1] | HOOD[arm[i+1]]
    starts = list(range(n-1))
    if not first:
        # Retain an opportunity to change the start of the arm in every generation.
        starts = sorted(set([*rng.sample(starts, min(8, len(starts))), *range(min(5, n-1))]))
    swaps = SWAPS if first else rng.sample(SWAPS, 12)
    for start in starts:
        for swap in swaps:
            translate = swap[arm[start]]
            mapped = []
            mask = 0
            changed = False
            for j in range(start+1, n):
                old = arm[j]
                new = old ^ translate ^ swap[old]
                if new == old and changed and not mask & right[j]:
                    yield arm[:start+1] + tuple(mapped) + arm[j:]
                if BIT[new] & left[start]:
                    break
                mapped.append(new)
                mask |= BIT[new]
                changed |= new != old
            else:
                if changed:
                    yield arm[:start+1] + tuple(mapped)


def extensions(arm, fixed, rng, nodes):
    """Search beyond several cuts at the tip. The node allowance applies to each cut."""
    for cut in (0, 2, 5, 9):
        if cut >= len(arm):
            continue
        root = arm[:len(arm)-cut]
        stack = [(root, fixed | blocked(root[:-1]))]
        for _ in range(nodes):
            if not stack:
                break
            path, unavailable = stack.pop()
            v = path[-1]
            choices = [w for w in NEIGHBOURS[v] if not unavailable & BIT[w]]
            if len(path) >= len(arm) - 2 and (not choices or len(path) >= len(arm) + 4):
                yield path
            if len(path) >= len(arm) + 4:
                continue
            rng.shuffle(choices)
            stack.extend((path+(w,), unavailable | HOOD[v]) for w in choices)


def select(paths, width, exclusions, rng, scores=None):
    """Keep compatible long arms, with separate places for distinct inner prefixes."""
    scored = sorted(sorted(paths), key=lambda p: (
        -(scores.get(p, -1) if scores else len(p)), -len(p), rng.random()))
    chosen = dict.fromkeys(scored[:max(1, width//4)])
    seen = set()
    for p in scored:
        prefix = p[1:17]
        if escaped(p, exclusions) and prefix not in seen:
            seen.add(prefix)
            chosen[p] = None
            if len(chosen) >= width * 3//4:
                break
    for p in scored:
        if len(chosen) >= width:
            break
        chosen[p] = None
    return list(chosen)


def partners(arms, others, left_cuts, right_cuts):
    """For every initial arm find the longest compatible arm in each eligible category."""
    ordered = sorted(others, key=lambda p: (-len(p), p))
    all_arms = (1 << len(ordered)) - 1
    forbidden = [0] * 512
    allowed = 0
    for j, p in enumerate(ordered):
        bit = 1 << j
        if escaped(p, right_cuts):
            allowed |= bit
        for v in p[1:]:
            forbidden[v] |= bit
    conflict = []
    for v in range(512):
        mask = forbidden[v]
        for w in NEIGHBOURS[v]:
            mask |= forbidden[w]
        conflict.append(mask)
    for p in arms:
        free = all_arms
        for v in p[1:]:
            free &= ~conflict[v]
        eligible = free & allowed if escaped(p, left_cuts) else 0
        for category, options in (("best", free), ("best_escaped", eligible)):
            if options:
                yield p, ordered[(options & -options).bit_length()-1], category


def search(bridge, core, generations, width, nodes, seed):
    rng = random.Random(seed + bridge)
    cuts = [prefixes(bridge, side) for side in ("left", "right")]
    fixed = [blocked(core[1:]), blocked(core[:-1])]
    parents = seeds(core)
    banks = [set(s) for s in parents]
    result = {"best": None, "best_escaped": None, "generations": []}
    for generation in range(generations+1):
        sizes = []
        for side in range(2):
            candidates = set(banks[side])
            for arm in sorted(parents[side]) if generation else ():
                changed = set(mutations(arm, fixed[side], rng, generation == 1))
                sampled = select(changed, max(width, 24), cuts[side], rng) if changed else []
                candidates.update(sampled)
                for p in [arm, *sampled[:4]]:
                    candidates.update(extensions(p, fixed[side], rng, nodes))
            sizes.append(len(candidates))
            if generation:
                candidates = set(select(candidates, 6*width, cuts[side], rng))
                candidates.update(parents[side])
            # Short trims can remove a conflict with the opposite arm.
            banks[side] = {p[:len(p)-k] for p in candidates
                           for k in range(min(7, len(p)))}
        scores = [{}, {}]
        for side in range(2):
            for p, q, category in partners(sorted(banks[side]), banks[1-side], cuts[side], cuts[1-side]):
                edges = len(core) + len(p) + len(q) - 3
                scores[side][p] = max(edges, scores[side].get(p, -1))
                record = result[category]
                if record is None or edges > record["edges"]:
                    l, r = (p, q) if side == 0 else (q, p)
                    path = list(l[:0:-1]) + core + list(r[1:])
                    closure.cube.verify(path)
                    assert len(path)-1 == edges
                    result[category] = dict(edges=edges, path=path, arm_lengths=[len(l)-1, len(r)-1])
        summary = dict(generation=generation, candidates=sizes, retained=list(map(len, banks)),
                       edges={k:v["edges"] if v else None for k,v in result.items() if k != "generations"})
        result["generations"].append(summary)
        print(bridge, summary, flush=True)
        if result["best"]["edges"] >= 192:
            break
        for side in range(2):
            parents[side] = select(banks[side], width, cuts[side], rng, scores[side])
            banks[side] = set(parents[side])
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--generations", type=int, default=5)
    parser.add_argument("--width", type=int, default=20)
    parser.add_argument("--nodes", type=int, default=96)
    parser.add_argument("--seed", type=int, default=296)
    parser.add_argument("--output", default="regrow.json")
    args = parser.parse_args()
    run = dict(settings=vars(args), bridges={})
    for bridge, core in sorted(bridges().items()):
        run["bridges"][str(bridge)] = search(bridge, core, args.generations, args.width, args.nodes, args.seed)
        dest = HERE / args.output
        tmp = dest.with_suffix(".tmp")
        tmp.write_text(json.dumps(run, separators=(",", ":"))+"\n", encoding="utf-8")
        tmp.replace(dest)
