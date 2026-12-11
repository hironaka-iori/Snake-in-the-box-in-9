"""Extend both ends of each six-edge arm directly in the whole six-cube."""
from collections import Counter
from itertools import groupby
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
NEAR = [sum(1 << (v ^ (1 << i)) for i in range(6)) for v in range(64)]


def replay(arm):
    free = (1 << 64) - 1
    for v in arm:
        free &= ~(1 << v)
    for v in arm[1:-1]:
        free &= ~NEAR[v]
    left, right = [], []
    counts = Counter()
    best = {}
    combinations_examined = 0

    def record():
        nonlocal combinations_examined
        combinations_examined += 1
        edges = len(left) + len(arm) + len(right) - 1
        if edges < 19:
            return
        seq = left[::-1] + arm + right
        runs = [list(group) for _, group in groupby(seq, lambda v: v >> 5)]
        returns = [i for i in range(1, len(runs) - 1)
                   if runs[i][0] < 32 and len(runs[i]) >= 3 and runs[i] != arm]
        if len(returns) < 2:
            return
        assert len(returns) == 2
        key = '-'.join(str(x) for x in sorted(len(runs[i]) - 1 for i in returns))
        counts[key, edges] += 1
        main = runs.index(arm)
        large = sorted([main, *returns])
        bridges = [runs[i + 1] for i in large[:-1]]
        assert all(v >= 32 for p in bridges for v in p)
        excess = [len(p) - 1 - (p[0] ^ p[-1]).bit_count() for p in bridges]
        for tag in ('any', 'two_short' if key == '2-2' else 'long_return',
                    'middle' if main == large[1] else 'outer',
                    str(excess.count(0)) + '_geodesic'):
            if edges > best.get(tag, {}).get('edges', -1):
                assert len(set(seq)) == len(seq)
                assert all(((u ^ seq[j]).bit_count() == 1) == (j == i + 1)
                           for i, u in enumerate(seq) for j in range(i + 1, len(seq)))
                best[tag] = dict(edges=edges, vertices=seq, return_lengths=key,
                                 connector_excess=excess)

    def extend_right(v, available, first):
        record()
        choices = available & NEAR[v]
        if first:
            choices &= 1 << (32 + v)
        while choices:
            bit = choices & -choices
            choices ^= bit
            right.append(bit.bit_length() - 1)
            extend_right(right[-1], available & ~NEAR[v], False)
            right.pop()

    def extend_left(v, available, first):
        extend_right(arm[-1], available & ~NEAR[v], True)
        choices = available & NEAR[v] & ~NEAR[arm[-1]]
        if first:
            choices &= 1 << (32 + v)
        while choices:
            bit = choices & -choices
            choices ^= bit
            left.append(bit.bit_length() - 1)
            extend_left(left[-1], available & ~NEAR[v], False)
            left.pop()

    extend_left(arm[0], free, True)
    return dict(arm=arm, extensions=combinations_examined, maxima=best,
                counts={f'{k}/{e}': n for (k, e), n in sorted(counts.items())})


if __name__ == '__main__':
    original = json.loads((HERE / 'six-cube.json').read_bytes())
    arms = sorted({tuple(row['arm']) for row in original['cases']})
    rows = [replay(list(arm)) for arm in arms]
    for arm, row in zip(arms, rows):
        totals = Counter()
        for case in original['cases']:
            if tuple(case['arm']) == arm:
                totals.update(case['by_edges'])
        assert {f'2-2/{e}': n for e, n in totals.items()} == {
            k: n for k, n in row['counts'].items() if k.startswith('2-2/')}
    keys = set().union(*(r['maxima'].keys() for r in rows))
    maxima = {k: max((r['maxima'][k] for r in rows if k in r['maxima']), key=lambda w: w['edges'])
              for k in sorted(keys)}
    out = dict(arms=rows, maxima=maxima, short_distributions_agree=True)
    (HERE / 'six-cube-replay.json').write_text(
        json.dumps(out, separators=(',', ':')) + '\n', encoding='utf-8', newline='\n')
    print(sum(r['extensions'] for r in rows), {k: v['edges'] for k, v in maxima.items()})
