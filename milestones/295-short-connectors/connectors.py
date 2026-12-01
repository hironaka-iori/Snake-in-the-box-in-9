"""Enumerate every shortest permissible connection between two prescribed runs."""
from collections import Counter, deque
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "294-wider-free-block"
sys.path.insert(0, str(HERE.parent / "292-rebuilding-a-free-block"))
import closure


def allowed_vertices(left, right):
    # A new vertex may touch either joining endpoint. A shortest path in the
    # resulting induced graph cannot have a chord to either endpoint.
    ports = {left[-1], right[0]}
    retained = set(left) | set(right)
    forbidden = retained - ports
    return ports | {v for v in range(512) if v not in retained and
                    forbidden.isdisjoint(closure.cube.NEAR[v])}


def distances(target, allowed):
    queue = deque([target])
    distance = {target: 0}
    while queue:
        v = queue.popleft()
        for w in closure.cube.NEAR[v]:
            if w in allowed and w not in distance:
                distance[w] = distance[v] + 1
                queue.append(w)
    return distance


def geodesics(v, target, distance):
    if v == target:
        yield [v]
        return
    for w in closure.cube.NEAR[v]:
        if distance.get(w) == distance[v] - 1:
            for tail in geodesics(w, target, distance):
                yield [v, *tail]


def catalogue():
    dim, seed = closure.donors()["changed-9"]
    records = json.loads((PREVIOUS / "middles.json").read_bytes())
    shorter = json.loads((PREVIOUS / "short-middles.json").read_bytes())["classes"]
    changed = json.loads((PREVIOUS / "changed-middles.json").read_bytes())
    prior = {r["id"]: r["status"] for r in map(json.loads,
             (PREVIOUS / "short-middle-decisions.jsonl").read_bytes().splitlines())}
    classes = {}
    pairs = {}
    baseline = Counter()
    for case in closure.cases("changed-9", dim, seed, 16, 80, 12):
        if len(case["blocks"]) != 2:
            continue
        first, second = [seed[a:b+1] for a,b in case["blocks"]]
        for left_order, left in (("forward", first), ("reverse", first[::-1])):
            for right_order, right in (("forward", second), ("reverse", second[::-1])):
                u, v = left[-1], right[0]
                pair = f"{case['start']}-{left_order}-{right_order}"
                allowed = allowed_vertices(left, right)
                distance = distances(v, allowed)
                row = dict(start=case["start"], blocks=case["blocks"], left_order=left_order,
                           right_order=right_order, ports=[u,v], allowed_vertices=len(allowed),
                           distance=distance.get(u), connectors=0)
                pairs[pair] = row
                if u not in distance:
                    continue
                for bridge in geodesics(u, v, distance):
                    middle = left + bridge[1:-1] + right
                    closure.cube.verify(middle)
                    key = "".join(map(str, closure.shape(middle)))
                    if key not in classes:
                        entry = dict(path=middle, occurrences=[], archived_191=key in records,
                                     archived_190=key in shorter, changed_corner=key in changed,
                                     prior_190_decision=prior.get(key))
                        classes[key] = entry
                        if key in records:
                            baseline["191_middle"] += 1
                        elif key in shorter:
                            baseline["190_middle_only"] += 1
                        else:
                            baseline["outside_archived_middles"] += 1
                    classes[key]["occurrences"].append(dict(pair=pair, interior=bridge[1:-1]))
                    row["connectors"] += 1
    assert len(pairs) == 24
    return dict(pairs=pairs, classes=classes, baseline=baseline)


if __name__ == "__main__":
    result = catalogue()
    (HERE / "connectors.json").write_text(json.dumps(result,separators=(",",":"))+"\n",
                                           encoding="utf8")
    print("endpoint pairs",len(result["pairs"]),"connected",sum(r["distance"] is not None for r in result["pairs"].values()))
    print("geodesics",sum(r["connectors"] for r in result["pairs"].values()),
          "shapes",len(result["classes"]),"baseline",result["baseline"])
