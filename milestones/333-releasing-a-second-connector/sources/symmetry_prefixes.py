"""Compare an independent central-prefix enumeration with the pinned Track I logs."""
from collections import Counter
import json
from urllib.request import urlopen


HEAD = '8278f9519b7be21c2c1715cbb8d3ce4cfa2c7c2e'
BASE = f'https://raw.githubusercontent.com/hironaka-iori/Snake-in-the-box-in-9/{HEAD}/milestones/42-new-methods/I/logs/'
NEIGHBOURS = [sum(1 << (v ^ (1 << i)) for i in range(9)) for v in range(512)]


def central_prefixes(pairs, flip, depth):
    ordinary = [a for a in range(2*pairs, 9) if not (flip and a == 2*pairs)]

    def reverse_vertex(v):
        for a in range(0, 2*pairs, 2):
            if ((v >> a) ^ (v >> (a+1))) & 1:
                v ^= 3 << a
        return v ^ (1 << (2*pairs)) if flip else v

    def walk(word, used_axes, tip, occupied):
        if len(word) == depth:
            yield word
            return
        for a in range(9):
            if a not in used_axes:
                if a < 2*pairs and a % 2 and a-1 not in used_axes:
                    continue
                if a < 2*pairs and a//2 and 2*(a//2-1) not in used_axes:
                    continue
                if a in ordinary[1:] and ordinary[ordinary.index(a)-1] not in used_axes:
                    continue
            u = tip ^ (1 << a)
            v = reverse_vertex(u)
            if u == v or (u ^ v).bit_count() == 1 or occupied & (1 << u):
                continue
            if (NEIGHBOURS[u] & occupied) == (1 << tip):
                yield from walk(word + (a,), used_axes | {a}, u, occupied | (1 << u) | (1 << v))

    return set(walk((), set(), 0, 1 | (1 << reverse_vertex(0))))


if __name__ == '__main__':
    for pairs, flip, depth in ((1,0,6), (1,1,6), (2,0,8), (2,1,8)):
        name = f'main_k{pairs}_e{192+flip}_d{depth}.jsonl'
        with urlopen(BASE + name, timeout=30) as response:
            records = [json.loads(line) for line in response]
        statuses = {tuple(row['prefix']): row['status'] for row in records}
        assert len(statuses) == len(records)
        assert all((row['n'], row['k'], row['w'], row['edges']) == (9,pairs,flip,192+flip) for row in records)
        assert set(statuses) == central_prefixes(pairs, flip, depth)
        print(name, dict(Counter(statuses.values())))
