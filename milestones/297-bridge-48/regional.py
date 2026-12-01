"""Bound the number of selected vertices in a patch around an induced Q9 path."""
from itertools import combinations
import json
from pathlib import Path
import sys


NEAR = tuple(sum(1 << (v ^ (1 << i)) for i in range(9)) for v in range(512))
LOW = tuple(sum(1 << v for v in range(512) if not v & (1 << i)) for i in range(9))


def bits(vertices):
    return sum(1 << v for v in vertices)


def members(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def reachable(seed, allowed):
    seen = seed
    frontier = seed
    while frontier:
        adjacent = 0
        for v in members(frontier):
            adjacent |= NEAR[v]
        frontier = adjacent & allowed & ~seen
        seen |= frontier
    return seen


def connects(fixed, seen, allowed):
    frontier = seen
    while fixed & ~seen and frontier:
        adjacent = 0
        for i, lower in enumerate(LOW):
            stride = 1 << i
            adjacent |= ((frontier & lower) << stride) | ((frontier & ~lower) >> stride)
        frontier = adjacent & allowed & ~seen
        seen |= frontier
    return not fixed & ~seen


def region_bound(possible, core, patch, *, with_deletions=True):
    """Return the exact maximum for the necessary conditions below.

    'possible' contains every vertex a completion may select. The nonempty
    'core' is a prescribed, consecutively ordered induced path. A candidate
    fixes exactly the chosen patch vertices and excludes all the others.
    The other vertices of 'possible' remain free. A maximum of -1 means
    that no local choice satisfies these necessary conditions.
    """
    possible = set(possible)
    core = tuple(core)
    patch = tuple(sorted(patch))
    pins = set(core)
    assert possible <= set(range(512)) and pins <= possible
    assert core and len(core) == len(pins)
    assert len(patch) == len(set(patch)) and set(patch) <= possible - pins
    core_mask = bits(core)
    endpoints = tuple(dict.fromkeys((core[0], core[-1])))
    endpoint_mask = bits(endpoints)
    for i, v in enumerate(core):
        neighbours = core[max(0, i-1):i] + core[i+1:i+2]
        assert NEAR[v] & core_mask == bits(neighbours)

    # A vertex attached to an internal core vertex branches. Two contacts
    # with the connected core would close a cycle.
    legal = set()
    contact = {}
    for v in possible - pins:
        touches = NEAR[v] & core_mask
        if touches.bit_count() <= 1 and not touches & ~endpoint_mask:
            legal.add(v)
            contact[v] = touches
    patch_mask = bits(patch)
    variables = sorted(set(patch) & legal)
    elsewhere = bits(legal) & ~patch_mask
    core_boundary = 0
    for tip in endpoints:
        core_boundary |= NEAR[tip]

    def attainable(choice):
        selected = bits(choice)
        once = core_boundary
        twice = 0
        three = 0
        saturated_neighbours = 0
        degree = {}
        for v in (*endpoints, *choice):
            degree[v] = (NEAR[v] & (core_mask | selected)).bit_count()
            if degree[v] > 2:
                return False
            if degree[v] == 2:
                saturated_neighbours |= NEAR[v]
        for v in choice:
            adjacent = NEAR[v]
            three |= twice & adjacent
            twice |= once & adjacent
            once |= adjacent
        outside = elsewhere & ~(three | saturated_neighbours)

        # A component of the patch may touch the core at most once.
        # Count its internal edges to detect a cycle even when it is detached.
        # An outside vertex with two contacts to one fixed component is unusable.
        pending = selected
        core_contacts = core_boundary
        connected = core_mask
        while pending:
            component = reachable(pending & -pending, pending)
            pending ^= component
            inside = list(members(component))
            if sum((NEAR[v] & component).bit_count() for v in inside) >= 2*len(inside):
                return False
            hits = sum(bool(contact[v]) for v in inside)
            if hits > 1:
                return False
            boundary = core_contacts if hits else 0
            for v in inside:
                outside &= ~(boundary & NEAR[v])
                boundary |= NEAR[v]
            if hits:
                core_contacts = boundary
                connected |= component

        forced_ends = 0
        for v, old in degree.items():
            if old == 2:
                continue
            available_degree = old + (NEAR[v] & outside).bit_count()
            if available_degree == 0:
                # A singleton core with no chosen patch vertices is itself a path.
                return len(core) + len(choice) == 1
            if available_degree == 1:
                forced_ends += 1
                if forced_ends > 2:
                    return False
        fixed = selected | core_mask
        return connects(fixed, connected, fixed | outside)

    best = -1
    example = []
    missing = set(patch) if with_deletions else set()
    without = {}
    for count in range(len(variables), -1, -1):
        for choice in combinations(variables, count):
            if best >= 0 and missing.issubset(choice):
                continue
            if not attainable(choice):
                continue
            if best < 0:
                best, example = count, list(choice)
            for v in missing.difference(choice):
                without[v] = count
            missing.intersection_update(choice)
            if not missing:
                return dict(cap=best, example=example, without=without)
    without.update((v, -1) for v in missing)
    return dict(cap=best, example=example, without=without)


if __name__ == "__main__":
    source = Path(sys.argv[1]).read_bytes() if len(sys.argv) > 1 else sys.stdin.buffer.read()
    print(json.dumps(region_bound(**json.loads(source)), sort_keys=True))
