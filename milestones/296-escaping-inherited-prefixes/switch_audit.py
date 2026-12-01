"""Check the labelled conditions for exchanging the two one-vertex bridges."""
from collections import deque
import json

from witness_audit import PREVIOUS, check_path, read


NEAR = [{w for w in range(512) if (v ^ w).bit_count() == 1} for v in range(512)]


def reachable(core):
    pins = set(core)
    tips = ({core[0]}, {core[-1]})
    optional = {v for v in range(512) if v not in pins and
                (not NEAR[v] & pins or NEAR[v] & pins in tips)}
    reached = {v for v in optional if NEAR[v] & pins}
    todo = list(reached)
    for v in todo:
        new = (NEAR[v] & optional) - reached
        reached.update(new)
        todo.extend(new)
    return pins | reached


def connect(core, exterior):
    """Find an induced completion with this specified sequence at a tail tip."""
    for p in (core, core[::-1]):
        start, end = p[-1], exterior[0]
        obstacles = set(p[:-1]) | set(exterior[1:])
        optional = {v for v in range(512) if v not in obstacles and not NEAR[v] & obstacles}
        allowed = optional | {start, end}
        todo = deque([start])
        previous = {start: None}
        while todo and end not in previous:
            u = todo.popleft()
            for v in sorted(NEAR[u] & allowed):
                if v not in previous:
                    previous[v] = u
                    todo.append(v)
        if end in previous:
            connector = [end]
            while connector[-1] != start:
                connector.append(previous[connector[-1]])
            q = p + connector[-2::-1] + exterior[1:]
            check_path(q)
            return q
    return None


def audit():
    cases = read(PREVIOUS / "connectors.json")["classes"]
    cores = {o["interior"][0]: c["path"] for c in cases.values() for o in c["occurrences"]
             if o["pair"] == "88-forward-reverse" and len(o["interior"]) == 1}
    assert cores.keys() == {48, 305}
    a, b = cores[48], cores[305]
    i, = (i for i in range(len(a)) if a[i] != b[i])
    assert len(a) == len(b) == 81 and (a[i], b[i]) == (48, 305)
    common = {a[i-1], a[i+1]}
    assert common == NEAR[48] & NEAR[305] == {49, 304}
    blockers = {}
    attained = {}
    for source, target in ((48, 305), (305, 48)):
        core = cores[source]
        check_path(core)
        allowed = reachable(core)
        assert target not in allowed
        blockers[source] = sorted((NEAR[target] - common) & allowed)
        attained[source] = {v: connect(core, [v]) for v in blockers[source]}
        assert all(attained[source].values())
    assert blockers == {48: [273, 289, 307, 309], 305: [56]}
    neighbours = sorted(NEAR[56] & reachable(b))
    assert neighbours == [40, 58]
    configurations = {}
    for segment in ([40, 56], [58, 56], [40, 56, 58]):
        p = connect(b, segment)
        assert p is not None
        configurations["-".join(map(str, segment))] = p

    internal_contacts = sorted((NEAR[42] & reachable(b)) - {40, 58})
    assert internal_contacts == [43,46] and (42 ^ 48).bit_count() >= 2
    assert all(len(NEAR[v] & {40,42,56,58}) == 2 for v in (40,42,56,58))
    endpoint_sites = {u: sorted(v for v in NEAR[u] if v not in a and NEAR[v].isdisjoint(a)) for u in (40,58)}
    assert endpoint_sites == {40: [8,41,42,296], 58: [26,42,59,62,314]}
    for u in (40,58):
        p = configurations[f"{u}-56"]
        retained = [48 if v == 305 else v for v in p[:-1]]
        assert retained[-1] == u
        check_path(retained)
        for v in endpoint_sites[u]:
            if v not in retained and NEAR[v] & set(retained) == {u}:
                check_path(retained+[v])
    p = configurations["40-56-58"]
    assert set(p).isdisjoint(internal_contacts)
    check_path([48 if v == 305 else 42 if v == 56 else v for v in p])

    shared = {}
    for r in map(json.loads, (PREVIOUS / "repair.jsonl").read_bytes().splitlines()):
        if r.get("length") != 185 or r["status"] != "witness" or 56 in r["path"]:
            continue
        p = r["path"]
        if not any(p[j:j+81] in (b, b[::-1]) for j in range(len(p)-80)):
            continue
        q = [48 if v == 305 else v for v in p]
        check_path(p)
        check_path(q)
        assert len(q) == 186 and set(q).isdisjoint(blockers[48])
        entry = shared.setdefault(tuple(p), dict(source_decisions=[], path_through_305=p, path_through_48=q))
        entry["source_decisions"].append(r["id"])
    assert shared
    return dict(common_neighbours=sorted(common), blockers=blockers, possible_neighbours_of_56=neighbours,
                simultaneous_internal_blockers=internal_contacts, possible_alternate_endpoints=endpoint_sites,
                reached_blocker_witnesses=attained, configurations=configurations, shared_185=list(shared.values()))


if __name__ == "__main__":
    print(json.dumps(audit(), separators=(",", ":")))
