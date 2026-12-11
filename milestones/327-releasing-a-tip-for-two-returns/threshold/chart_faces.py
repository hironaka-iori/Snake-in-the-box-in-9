"""Upper bounds on a far four-face with forced crossings and native run pairings."""
from functools import lru_cache
from itertools import combinations
from math import comb
from local_faces import capacities, slices

ADJ = [sum(1 << (v ^ (1 << i)) for i in range(4)) for v in range(16)]


@lru_cache(maxsize=40000)
def local_cap(allowed, required, paired):
    table = capacities()
    free = allowed ^ required
    sub = free
    best = -1
    while True:
        mask = sub | required
        size = mask.bit_count()
        if size > best and table[mask] == size and all(
                (mask & ADJ[v]).bit_count() <= 1 for v in range(16) if required >> v & 1):
            for x,y in paired:
                seen = 1 << x
                todo = seen
                while todo:
                    bit = todo & -todo
                    todo ^= bit
                    more = ADJ[bit.bit_length()-1] & mask & ~seen
                    seen |= more
                    todo |= more
                if seen >> y & 1:
                    break
            else:
                best = size
        if sub == 0:
            break
        sub = (sub-1) & free
    return best


def add_chart_faces(f, far, records):
    count = 0
    base = capacities()
    for sites in slices(4):
        local = {v:i for i,v in enumerate(sites)}
        available = sum(1 << i for v,i in local.items() if v in far)
        previous = base[available]
        if previous < 2:
            continue
        cap = -1
        patterns = set()
        for _, runs, native, ports, _ in records:
            present = sum(1 << local[v] for v in ports & local.keys())
            allowed = available & ~sum(1 << local[v] for v in (native-ports) & local.keys())
            pairs = tuple(sorted((min(local[p[0]],local[p[-1]]),max(local[p[0]],local[p[-1]]))
                                 for p in runs if len(p)>1 and {p[0],p[-1]} <= ports & local.keys()))
            pattern = (allowed,present,pairs)
            if pattern in patterns:
                continue
            patterns.add(pattern)
            cap = max(cap,local_cap(*pattern))
            if cap == previous:
                break
        if cap >= previous:
            continue
        count += 1
        variables = [far[v] for v in sites if v in far]
        if cap < 0:
            f.clauses.append([])
        elif comb(len(variables),cap+1)<=64:
            f.clauses.extend([-z for z in group] for group in combinations(variables,cap+1))
        else:
            f.at_most(variables,cap)
    return count
