"""Exhibit attainable floors from the archived Round 253 word-overlap matrix."""
from heapq import heappop, heappush
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CATALOGUE = next(HERE.parent.glob('253-*'))
sys.path.insert(0, str(CATALOGUE))
from thresholds import concrete_edge, transitions


def main():
    data = json.loads((CATALOGUE / 'thresholds.json').read_bytes())
    paths_by_id = json.loads((CATALOGUE / 'closure.json').read_bytes())['paths']
    paths = [paths_by_id[shape] for shape in data['identities']]
    words = list(map(transitions, paths))
    triangle = data['direct_upper_triangle']
    refs = data['reference_indices']
    count = len(paths)
    start = refs['20']
    strength = [0] * count
    strength[start] = len(words[start])
    parents = [None] * count
    heap = [(-strength[start], start)]
    while heap:
        minus_floor, u = heappop(heap)
        if -minus_floor != strength[u]:
            continue
        for v in range(count):
            if v == u:
                continue
            i, j = min(u, v), max(u, v)
            floor = min(strength[u], triangle[i][j-i-1])
            if floor > strength[v]:
                strength[v] = floor
                parents[v] = u
                heappush(heap, (-floor, v))
    result = {}
    for name, target in refs.items():
        if ':' in name or len(words[target]) != 96:
            continue
        steps = []
        node = target
        while node != start:
            prev = parents[node]
            i, j = min(prev, node), max(prev, node)
            length = triangle[i][j-i-1]
            steps.append(concrete_edge(paths, words, prev, node, length))
            node = prev
        result[name] = dict(attained=strength[target], steps=steps[::-1])
    (HERE / 'eight-overlap-routes.json').write_text(
        json.dumps(result, separators=(',', ':'))+'\n')
    print({key: val['attained'] for key, val in result.items()})


if __name__ == '__main__':
    main()
