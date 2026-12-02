"""Count occupied coordinate patterns on the eight- and nine-cube witnesses."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
MILESTONES = HERE.parents[1]
sys.path.insert(0, str(MILESTONES / '312-lifting-a-donor-interval/lifts'))
from lift import inputs


def survey(paths, dimension):
    result = {}
    for width in (2, 3, 4):
        populations = Counter()
        least_per_snake = Counter()
        first = {}
        for number, path in enumerate(paths):
            masks = [sum(1 << i for i, vertex in enumerate(path) if vertex & (1 << axis))
                     for axis in range(dimension)]
            counts = []
            for axes in combinations(range(dimension), width):
                fibres = [(1 << len(path)) - 1]
                for axis in axes:
                    fibres = [group for sites in fibres
                              for group in (sites & masks[axis], sites & ~masks[axis]) if group]
                count = len(fibres)
                populations[count] += 1
                counts.append(count)
                if count not in first:
                    mask = sum(1 << axis for axis in axes)
                    assert len({v & mask for v in path}) == count
                    first[count] = dict(source=number, axes=list(axes))
            least_per_snake[min(counts)] += 1
        result[width] = dict(across_all_projections=dict(sorted(populations.items())),
                             minimum_by_snake=dict(sorted(least_per_snake.items())),
                             examples=first)
    return result


if __name__ == '__main__':
    eight = json.loads((MILESTONES / '248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    n, nine = inputs('records')
    banks = [('eight96', 8, [r['path'] for r in eight if r['edges'] == 96]),
             ('eight98', 8, [r['path'] for r in eight if r['edges'] == 98]),
             ('nine191', n, nine)]
    result = {name: dict(donors=len(paths), projections=survey(paths, dimension))
              for name, dimension, paths in banks}
    (HERE / 'archive.json').write_text(json.dumps(result, indent=2) + '\n', encoding='ascii')
    for name, row in result.items():
        print(name, [record['minimum_by_snake'] for record in row['projections'].values()])
