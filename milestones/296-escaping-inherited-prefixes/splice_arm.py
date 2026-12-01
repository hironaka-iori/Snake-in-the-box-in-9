"""Reconnect retained distant donor sections to a fixed middle, outside excluded prefixes."""
import argparse
import json
import random
from collections import deque
from importlib.util import module_from_spec, spec_from_file_location

from escape import HERE, archives, bridges, closure, latest
arm_spec = spec_from_file_location("round296_regrow", HERE/"regrow.py")
arm_tools = module_from_spec(arm_spec)
arm_spec.loader.exec_module(arm_tools)
BIT, HOOD, NEIGHBOURS = arm_tools.BIT, arm_tools.HOOD, arm_tools.NEIGHBOURS
blocked, partners, seeds = arm_tools.blocked, arm_tools.partners, arm_tools.seeds


def exclusions(bridge, newer):
    out = [set(), set()]
    for catalogue, decisions in archives().values():
        for key, data in catalogue.items():
            if decisions[key]["status"] not in ("capacity", "excluded") and key not in newer:
                continue
            for e in data["examples"]:
                if e["bridge"] == bridge:
                    out[e["side"] == "right"].add(tuple(e["tail"]))
    return out


def clear(arm, cuts):
    return arm[1:9] not in cuts and arm[1:17] not in cuts


def distances(target, forbidden):
    distance = [513] * 512
    distance[target] = 0
    q = deque([target])
    while q:
        v = q.popleft()
        for w in NEIGHBOURS[v]:
            if distance[w] == 513 and not BIT[w] & forbidden:
                distance[w] = distance[v] + 1
                q.append(w)
    return distance


def connect(anchor, suffix, excluded, cut, max_edges, allowance, rng):
    """Enumerate induced paths between the designated ports of two fixed components."""
    target = suffix[0]
    distance = distances(target, excluded)
    if distance[anchor] > max_edges:
        return [], 0, False
    # The anchor itself can be in the footprint of its adjacent middle vertex.
    # Its first step must be outside that footprint.
    arm = [anchor]
    found = []
    visited = 0
    truncated = False

    def visit(tip, closed):
        nonlocal visited, truncated
        if visited == allowance:
            truncated = True
            return
        visited += 1
        remaining = max_edges - len(arm) + 1
        if distance[tip] > remaining:
            return
        if (tip ^ target).bit_count() == 1:
            # Taking another step would leave a chord to the far port.
            if not BIT[target] & closed:
                joined = tuple(arm) + suffix
                if clear(joined, cut):
                    found.append(joined)
            return
        moves = [w for w in NEIGHBOURS[tip]
                 if not BIT[w] & (excluded | closed) and distance[w] < remaining]
        rng.shuffle(moves)
        for w in moves:
            arm.append(w)
            if len(arm) not in (9, 17) or tuple(arm[1:]) not in cut:
                visit(w, closed | HOOD[tip])
            arm.pop()
            if truncated:
                break

    # Both ports abut the fixed components and are protected by those components'
    # footprints. BFS uses the ports as endpoints, not as forbidden internal sites.
    visit(anchor, 0)
    return found, visited, truncated


def templates(donors):
    result = {}
    for p in sorted(donors):
        for gap in (5, 8, 11, 14, 18, 22, 27, 34):
            for trim in (0, 3, 7, 12):
                end = len(p)-trim
                if end-gap >= 4:
                    suffix = p[gap:end]
                    result[suffix] = max(gap, result.get(suffix, 0))
    return sorted(result.items(), key=lambda row: (-len(row[0]), row[0]))


def combine(core, banks, cuts, best):
    for l, r, category in partners(sorted(banks[0]), banks[1], cuts[0], cuts[1]):
        if category != "best":
            continue
        edges = len(core) + len(l) + len(r) - 3
        if best and edges <= best["edges"]:
            continue
        path = list(l[:0:-1]) + core + list(r[1:])
        closure.cube.verify(path)
        assert len(path) == edges+1 and clear(l, cuts[0]) and clear(r, cuts[1])
        best = dict(edges=edges, path=path, arm_lengths=[len(l)-1, len(r)-1])
    return best


def search(bridge, core, snapshot, args):
    rng = random.Random(args.seed + bridge)
    cuts = exclusions(bridge, snapshot)
    source = seeds(core)
    banks = [{arm[:n] for arm in src for n in range(1, len(arm)+1)
              if clear(arm[:n], cut)} for src,cut in zip(source,cuts)]
    ends = [templates(src) for src in source]
    middle = blocked(core)
    # A retained outer section starts at least five edges from its attachment.
    ends = [[(p,j) for p,j in bank if not any(BIT[v] & middle for v in p)] for bank in ends]
    masks = {p:sum(BIT[v] for v in p) for bank in ends for p,_ in bank}
    footprints = {p:blocked(p) for p in masks}
    singles = [(left, None) for left in ends[0]] + [(None, right) for right in ends[1]]
    paired = [(left,right) for left in ends[0] for right in ends[1]
              if not masks[left[0]] & footprints[right[0]]]
    # Favour long jointly retainable suffixes; the seed resolves score ties.
    rng.shuffle(paired)
    paired.sort(key=lambda pair: -(len(pair[0][0])+len(pair[1][0])))
    result = dict(templates=list(map(len,ends)), single_jobs=len(singles), paired_jobs=len(paired),
                  examined=0, visited=0, truncated=0, connector_runs=0, productive=0,
                  best=combine(core,banks,cuts,None))
    initial = dict(result["best"])
    relevant = [blocked(core[1:]), blocked(core[:-1])]
    for i, plan in enumerate(singles + paired[:args.pairs]):
        for side, own in enumerate(plan):
            if not own:
                continue
            suffix,gap = own
            other = plan[1-side]
            # Remote sections of the opposite arm and the fixed middle are protected.
            excluded = relevant[side] | blocked(suffix[1:])
            if other:
                excluded |= footprints[other[0]]
            anchor = core[0] if side == 0 else core[-1]
            excluded &= ~(BIT[anchor] | BIT[suffix[0]])
            candidates, visited, truncated = connect(
                anchor,suffix,excluded,cuts[side],gap+args.extra,args.nodes,rng)
            result["visited"] += visited
            result["truncated"] += int(truncated)
            result["connector_runs"] += 1
            result["productive"] += bool(candidates)
            # Preserve prefix diversity and keep long solutions to this particular splice.
            candidates.sort(key=len, reverse=True)
            seen = set()
            for arm in candidates:
                key = (arm[1:17], len(arm))
                if key not in seen:
                    seen.add(key)
                    for k in range(min(3, len(arm))):
                        banks[side].add(arm[:len(arm)-k])
                if len(seen) >= args.keep:
                    break
        result["examined"] += 1
        if (i+1) % 200 == 0 or i+1 == len(singles):
            result["best"] = combine(core,banks,cuts,result["best"])
            print(bridge,i+1,result["best"]["edges"],list(map(len,banks)),flush=True)
            if result["best"]["edges"] >= 192:
                break
    result["best"] = combine(core,banks,cuts,result["best"])
    result["initial"] = initial
    result["bank_sizes"] = list(map(len,banks))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--pairs",type=int,default=200)
    parser.add_argument("--nodes",type=int,default=500)
    parser.add_argument("--extra",type=int,default=10)
    parser.add_argument("--keep",type=int,default=12)
    parser.add_argument("--seed",type=int,default=296)
    parser.add_argument("--output",default="splice-arm.json")
    args = parser.parse_args()
    snap = sorted(k for k,r in latest(HERE/"prefix-191.jsonl").items() if r["status"]=="excluded")
    result = dict(settings=vars(args),certified_prefixes=snap,bridges={})
    for b,core in sorted(bridges().items()):
        row = search(b,core,snap,args)
        result["bridges"][str(b)] = row
        (HERE/args.output).write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf-8")
        print(b,row["best"]["edges"],row["examined"],row["truncated"],flush=True)
