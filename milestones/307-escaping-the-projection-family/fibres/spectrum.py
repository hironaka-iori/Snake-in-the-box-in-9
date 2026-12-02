"""Compare the rank criterion with the induced path forests of the four-cube."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
import json
from pathlib import Path


def rank(words):
    pivots = {}
    for word in words:
        while word:
            index = word.bit_length()
            if index not in pivots:
                pivots[index] = word
                break
            word ^= pivots[index]
    return len(pivots)


def matrix_criterion(rows, ncols):
    cols = [sum(((row >> j) & 1) << i for i, row in enumerate(rows)) for j in range(ncols)]
    mask = (1 << ncols) - 1
    centred = [word ^ (mask if word & 1 else 0) for word in (row ^ rows[0] for row in rows)]
    capacity = sum((max(Counter(lines).values()) - 1).bit_length() for lines in (rows, cols))
    return rank(centred) + capacity <= 2


def criterion(signature):
    edges, side = [], ([], [])
    for size, start in signature:
        offset = sum(map(len, side))
        for k in range(size):
            side[(start + k) % 2].append(offset + k)
            if k:
                edges.append((offset + k - 1, offset + k))
    if not all(side):
        return max(map(len, side)) <= 8
    adj = {frozenset(edge) for edge in edges}
    rows = [sum(1 << j for j, b in enumerate(side[1]) if frozenset((a,b)) in adj) for a in side[0]]
    return matrix_criterion(rows, len(side[1]))


def candidates():
    kinds = [(size, start) for size in range(1, 17) for start in range(1 + size % 2)]

    def extend(prefix, even, odd, first):
        yield prefix
        for i in range(first, len(kinds)):
            size, start = kinds[i]
            left = (size + 1 - start) // 2
            right = size - left
            if even + left <= 8 and odd + right <= 8:
                yield from extend(prefix + ((size, start),), even + left, odd + right, i)

    yield from extend((), 0, 0, 0)


def cube_signatures():
    neighbours = [sum(1 << (v ^ (1 << d)) for d in range(4)) for v in range(16)]
    multiplicity = Counter()
    for chosen in range(1 << 16):
        unvisited = chosen
        parts = []
        while unvisited:
            frontier = unvisited & -unvisited
            vertices, endpoints, degrees = [], [], 0
            while frontier:
                singleton = frontier & -frontier
                frontier ^= singleton
                unvisited ^= singleton
                vertex = singleton.bit_length() - 1
                near = chosen & neighbours[vertex]
                degree = near.bit_count()
                if degree > 2:
                    break
                vertices.append(vertex)
                degrees += degree
                if degree < 2:
                    endpoints.append(vertex)
                frontier |= near & unvisited
            if degree > 2 or degrees != 2 * (len(vertices) - 1):
                break
            size = len(vertices)
            parts.append((size, endpoints[0].bit_count() % 2 if size % 2 else 0))
        else:
            multiplicity[tuple(sorted(parts))] += 1
    return multiplicity


def four_by_four():
    even = [v for v in range(16) if v.bit_count() % 2 == 0]
    odd = [v for v in range(16) if v.bit_count() % 2 == 1]
    direct = set()
    for fixed in permutations(odd, 4):
        rows = [sum(1 << j for j, x in enumerate(fixed) if (v ^ x).bit_count() == 1) for v in even]
        for chosen in combinations(rows, 4):
            direct.add(tuple(sorted(chosen)))
    total = 0
    for code in range(1 << 16):
        rows = [(code >> (4*i)) & 15 for i in range(4)]
        found = tuple(sorted(rows)) in direct
        if found != matrix_criterion(rows, 4):
            raise ValueError(rows)
        total += found
    return total


def main():
    direct = cube_signatures()
    possible = list(candidates())
    predicted = {key for key in possible if criterion(key)}
    if predicted != set(direct):
        raise ValueError(sorted(predicted ^ set(direct))[:10])
    by_parts = defaultdict(list)
    for key in sorted(predicted):
        by_parts[len(key)].append(sum(size for size, _ in key))
    result = dict(four_by_four_labelled_matrices=2**16, four_by_four_realisable=four_by_four(),
                  cube_subsets=2**16, cube_path_forest_subsets=sum(direct.values()),
                  candidate_signatures=len(possible), realised_signatures=len(predicted),
                  max_vertices_by_components={k:max(v) for k,v in sorted(by_parts.items())},
                  signatures_by_components={k:len(v) for k,v in sorted(by_parts.items())},
                  signature_format="Each component is [number of vertices, endpoint parity if odd order; otherwise 0].",
                  realised=[dict(components=k, subsets=direct[k]) for k in sorted(predicted)])
    output = Path(__file__).with_name('spectrum.json')
    output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8', newline='\n')
    print({k:v for k,v in result.items() if k != 'realised'})


if __name__ == '__main__':
    main()
