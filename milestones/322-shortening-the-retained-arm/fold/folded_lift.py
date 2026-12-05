"""Lift a walk in Q_n through the map merging two coordinate directions."""
from collections import deque


def lift(walk, dimension, axis):
    """Return one induced lift and its number of sheet assignments."""
    split = 1 << axis
    equations = [[] for _ in walk]
    for j, vertex in enumerate(walk):
        if not 0 <= vertex < 1 << dimension:
            raise ValueError("vertex outside the cube")
        for i in range(j):
            delta = walk[i] ^ vertex
            if j == i + 1:
                if delta.bit_count() != 1:
                    raise ValueError("input is not a cube walk")
                if delta == split:
                    continue
                parity = 0
            else:
                if delta == split:
                    return None, 0
                if delta.bit_count() > 1:
                    continue
                parity = 1
            equations[i].append((j, parity))
            equations[j].append((i, parity))
    sheets = [None] * len(walk)
    components = 0
    for root in range(len(walk)):
        if sheets[root] is not None:
            continue
        components += 1
        sheets[root] = 0
        queue = deque([root])
        while queue:
            i = queue.popleft()
            for j, parity in equations[i]:
                value = sheets[i] ^ parity
                if sheets[j] is None:
                    sheets[j] = value
                    queue.append(j)
                elif sheets[j] != value:
                    return None, 0
    return [v ^ ((split | (1 << dimension)) * s)
            for v, s in zip(walk, sheets)], 1 << components


def check_path(path, dimension):
    if not all(0 <= v < 1 << dimension for v in path):
        raise ValueError("vertex outside the cube")
    for j, v in enumerate(path):
        for i, u in enumerate(path[:j]):
            distance = (v ^ u).bit_count()
            if distance == 0 or (distance == 1) != (i + 1 == j):
                raise ValueError((i, j, distance))
