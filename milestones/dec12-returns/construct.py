"""Check the 184-edge and 185-edge orders with longer tips 1 and 97."""
from itertools import combinations, product
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
M = HERE.parent
CAT = M / '336-removing-the-native-extension/next'
LONG = json.loads(gzip.decompress((CAT / 'paths-34.json.gz').read_bytes()))
PARENT = M / '339-rebuilding-at-1-and-97/joined-212.json'


def order(sites, index, start, edges, has42, has193=False):
    assert len(sites) == edges + 1 and all(0 <= v < 512 for v in sites)
    graph = {v: {v ^ (1 << j) for j in range(9)} & sites for v in sites}
    assert len(graph[start]) == 1
    path = [start]
    while True:
        rest = graph[path[-1]] - set(path)
        if not rest:
            break
        v, = rest
        path.append(v)
    assert set(path) == sites
    for i, j in combinations(range(len(path)), 2):
        assert ((path[i] ^ path[j]).bit_count() == 1) == (j == i + 1)
    root = M / '331-rebuilding-the-longer-return'
    arm1, arm2 = json.loads((root / 'census.json').read_bytes())['fixed']
    short, = json.loads(gzip.decompress((root / 'maximum-18.json.gz').read_bytes()))
    expected = set(arm1 + arm2 + short + LONG[index]) | ({42} if has42 else set())
    if has193:
        expected.add(193)
    assert {v for v in path if v < 256} == expected
    for p in (short, LONG[index]):
        assert p[0]+256 in sites and p[-1]+256 in sites
    return path


def construct():
    parent = json.loads(PARENT.read_bytes())['vertices']
    assert order(set(parent), 212, 395, 180, True) == parent
    step = set(parent) - {42, 298, 322, 361, 365}
    step |= {258, 266, 290, 339, 363, 369, 371}
    yield 212, order(step, 212, 395, 182, False)
    far = {v for v in step if v >= 256} - {258, 263, 266, 299, 323, 339, 363}
    far |= {267, 298, 314, 322, 338, 359, 370, 465, 467}
    other = {v for v in step if v < 256} - set(LONG[212])
    for index, has42 in product((207, 216), (False, True)):
        sites = other | set(LONG[index]) | far
        if has42:
            sites = (sites - {290}) | {42}
        yield index, order(sites, index, 465, 184, has42)


def reflected(v):
    # Swap and complement coordinates 5 and 6.
    return v ^ 96 if (v >> 5) % 2 == (v >> 6) % 2 else v


def extended():
    source = json.loads((HERE / 'record-185.json').read_bytes())
    path = source['path']
    sites = set(path)
    assert source['index'] == 212 and source['length'] == 185
    assert order(sites, 212, 133, 185, True, True) == path
    assert not ({388, 389, 484, 485} & sites)
    assert set(map(reflected, LONG[212])) == set(LONG[197])
    reflected_sites = set(map(reflected, sites))
    assert 132 in reflected_sites and 228 not in reflected_sites
    restored = (reflected_sites - {132}) | {228}
    for index, support in ((212, sites), (197, restored)):
        assert 299 in support and 314 not in support
        for other in (support, (support - {299}) | {314}):
            yield index, order(other, index, 133, 185, True, True)


if __name__ == '__main__':
    for index, path in [*construct(), *extended()]:
        print(index, 'edges', len(path)-1, '42', 42 in path,
              'ends', path[0], path[-1], 'pairs', len(path)*(len(path)-1)//2)
        if index == 216 and 42 in path:
            assert json.loads((HERE / 'record-184.json').read_bytes()) == dict(
                index=index, length=184, path=path)
