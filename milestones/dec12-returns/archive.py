"""Survey adjacent optimal five-face intervals in the 191-edge archive."""
from collections import Counter, defaultdict
from itertools import combinations
import json

from chambers import short_pairs
from solve import HERE, N, verify


def signature(path):
    def orient(vertices):
        used = {}
        return tuple(used.setdefault(a ^ b, len(used)) for a, b in zip(vertices, vertices[1:]))
    return min(orient(path), orient(path[::-1]))


def intervals(path):
    for i in range(len(path)-13):
        axes = 0
        for v in path[i:i+14]:
            axes |= v ^ path[i]
        if axes.bit_count() == 5:
            yield axes, i


def longest(path, available):
    start = best = 0
    length = 0
    for i, v in enumerate(path):
        if v not in available:
            start = i + 1
        elif i + 1 - start > length:
            best, length = start, i+1-start
    return best, path[best:best+length]


def survey():
    shapes, _ = short_pairs()
    codes = [signature(s) for s in shapes]
    assert len(set(codes)) == 4
    bank = json.loads((HERE.parents[1]/'work/bank9.json').read_bytes())
    assert len(bank) == 131
    face_count, pair_count = Counter(), Counter()
    best = []
    for index, row in enumerate(bank):
        path = row['vertex_sequence']
        assert len(path) == 192
        verify(path)
        faces = defaultdict(list)
        for axes, i in intervals(path):
            q = path[i:i+14]
            assert codes.index(signature(q)) == 0
            assert set(q) == {v for v in path if (v ^ q[0]) & ~axes == 0}
            faces[axes].append(i)
        face_count[sum(map(len, faces.values()))] += 1
        n = 0
        for axes, placements in faces.items():
            for i, j in combinations(placements, 2):
                split = (path[i] ^ path[j]) & ~axes
                if split.bit_count() != 1:
                    continue
                n += 1
                shorts = path[i:i+14] + path[j:j+14]
                allowed = set(path) - set(shorts) - set.union(*(N[v] for v in shorts))
                for bit in range(9):
                    fixed = 1 << bit
                    if (axes | split) & fixed:
                        continue
                    partition = fixed | split
                    a, left = longest(path, {v for v in allowed if (v ^ path[i]) & partition == 0})
                    b, right = longest(path, {v for v in allowed if (v ^ path[j]) & partition == 0})
                    assert len(left) + len(right) <= 72
                    if len(left) + len(right) == 72:
                        assert len(left) == len(right) == 36
                        assert all(N[v].isdisjoint(right) for v in left)
                        best.append((index, i, j, bit, a, b))
        pair_count[n] += 1
    assert face_count == {0:4, 5:6, 6:60, 7:49, 8:12}
    assert pair_count == {0:5, 1:21, 2:65, 3:8, 4:32}
    assert len(best) == 27
    print('Five-face counts per snake', sorted(face_count.items()))
    print('Adjacent pairs per snake', sorted(pair_count.items()))
    print('Sum 70, by donor, short starts, fixed bit and long starts', best)


if __name__ == '__main__':
    survey()
