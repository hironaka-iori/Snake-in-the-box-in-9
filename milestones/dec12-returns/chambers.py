"""Classify four mutually nonadjacent native subpaths under two adjacent Q5 constraints."""
import argparse
from collections import defaultdict
from itertools import permutations
from hashlib import sha256
import gzip
import json
from pathlib import Path
import subprocess

from solve import A, SHORT, N, enumerate_paths, verify

HERE = Path(__file__).resolve().parent
CENSUS = HERE / 'chambers.json'
CASES = HERE / 'sum71.json.gz'


def mask(vertices):
    return sum(1 << v for v in vertices)


def short_pairs():
    """Normalize the lower Q5, then list every allowed position of the upper Q5."""
    counts, paths = enumerate_paths(range(32), 13)
    assert sum(counts) == 1317952 and counts[13] == 30720 and not any(counts[14:])
    supports = {mask(p) for p in paths}
    assert len(supports) == len(paths) == 15360
    shapes = []
    images = {}
    for p in paths:
        if mask(p) in images:
            continue
        i = len(shapes)
        shapes.append(list(p))
        assert set(range(32)) <= set(p).union(*(N[v] for v in p))
        assert {u ^ v for u, v in zip(p, p[1:])} == {1, 2, 4, 8, 16}
        for perm in permutations(range(5)):
            pi = [sum(((v >> t) & 1) << j for j, t in enumerate(perm)) for v in range(32)]
            for offset in range(32):
                tr = bytes(x ^ offset for x in pi)
                key = mask(tr[x] for x in p)
                assert key not in images
                images[key] = (i, tr)
    assert len(shapes) == 4 and images.keys() == supports

    pairs = []
    for i, p in enumerate(shapes):
        # An overlap can give a cross edge only between two tips.
        for q in paths:
            same = set(p).intersection(q)
            if same:
                assert not (same <= {p[0], p[-1]} and same <= {q[0], q[-1]})
        compatible = sorted(key for key in images if not key & mask(p))
        for rank, key in enumerate(compatible):
            j, tr = images[key]
            transform = bytes((v & 96) | tr[v & 31] for v in range(128))
            pairs.append((i, rank, j, transform))
    assert [sum(i == t for i, *_ in pairs) for t in range(4)] == [1, 6, 4, 6]
    # The two short paths used in the marked-arm problem belong to type 0.
    for path in ([42] + A, SHORT):
        assert images[mask(v & 31 for v in path)][0] == 0
    return shapes, pairs


def domain(p):
    """Sites of the seven-cube not in or adjacent to the short path in cell 32."""
    row = {v + 32 for v in p}
    possible = set(range(128)) - row - set.union(*(N[v] for v in row))
    assert possible == set(range(64, 96)) | {
        v+h for v in range(32) if v not in p for h in (0, 96)}
    assert len(possible) == 68
    return possible


def chamber(exe, shape):
    labels = domain(shape)
    by_length = defaultdict(list)
    with subprocess.Popen([exe, '33'], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as proc:
        proc.stdin.write((' '.join(map(str, sorted(labels))) + '\n').encode())
        proc.stdin.close()
        for line in proc.stdout:
            path = bytes(map(int, line.split()))
            assert path[0] < path[-1] and set(path) <= labels
            verify(path)
            by_length[len(path)-1].append(path)
        counts = dict(tuple(map(int, row.split())) for row in proc.stderr.read().splitlines())
        assert proc.wait() == 0
    assert max(counts) == 37 and sorted(by_length) == list(range(33,38))
    for k, paths in by_length.items():
        assert len(set(paths)) == len(paths) and counts[k] == 2 * len(paths)
    print('Oriented prefixes', sum(counts.values()), 'long paths',
          [len(by_length[k]) for k in range(33,38)], flush=True)
    return by_length, [counts[k] for k in range(38)]


def compatible(left, right, transform):
    """For each lower path, delete all upper paths using any of its seven-bit labels."""
    incidence = [0] * 128
    for i, p in enumerate(right):
        bit = 1 << i
        for v in p:
            incidence[transform[v]] |= bit
    all_paths = (1 << len(right)) - 1
    for u in left:
        free = all_paths
        for v in u:
            free &= ~incidence[v]
            if not free:
                break
        while free:
            bit = free & -free
            free ^= bit
            yield u, right[bit.bit_length()-1]


def check_runs(runs):
    sites = set().union(*runs)
    assert len(sites) == sum(map(len, runs)) and max(sites) < 256
    assert [len(p) for p in runs[:2]] == [14, 14]
    assert all(v >> 5 == 1 for v in runs[0]) and all(v >> 5 == 5 for v in runs[1])
    assert all(v < 128 for v in runs[2]) and all(v >= 128 for v in runs[3])
    for p in runs:
        verify(p)
        for i, v in enumerate(p):
            assert N[v] & sites == set(p[max(i-1,0):i]+p[i+1:i+2])
    if len(sites) == 102:
        interior = set().union(*(p[1:-1] for p in runs))
        remaining = set(range(256)) - sites - set.union(*(N[v] for v in interior))
        assert len(remaining) == 4
        assert all(N[v].isdisjoint(sites | remaining) for v in remaining)
    return frozenset(sites)


def symmetry_classes(maximal):
    """Use only two explicit isometries to reduce the extension search."""
    supports = [check_runs(row['runs']) for row in maximal]
    position = {mask(s): i for i, s in enumerate(supports)}
    assert len(supports) == len(position)
    groups = []
    seen = set()
    checked = set()
    for index, row in enumerate(maximal):
        if index in seen:
            continue
        # Exchange the seven-cubes and normalize the new lower short path.
        tr = row['map']
        flip = [tr.index(v & 31) | (v & 96) | ((v ^ 128) & 128) for v in range(256)]
        # Swap axes 5 and 6 and complement both, keeping the short cell fixed.
        mirror = [v ^ 96 if (v >> 5) % 2 == (v >> 6) % 2 else v for v in range(256)]
        for f in (flip, mirror):
            if bytes(f) in checked:
                continue
            assert sorted(f) == list(range(256))
            assert all(f[u] in N[f[v]] for v in range(256) for u in N[v] if u < 256)
            checked.add(bytes(f))
        s = supports[index]
        images = [s, {mirror[v] for v in s}, {flip[v] for v in s}, {mirror[flip[v]] for v in s}]
        group = sorted({position[mask(x)] for x in images})
        assert not (set(group) & seen)
        groups.append(group)
        seen.update(group)
    assert seen == set(range(len(maximal)))
    return groups


def sum71(shapes, pairs, catalogues):
    rows = []
    for i, rank, j, tr in pairs:
        for a in range(34, 38):
            b = 71 - a
            for low, high in compatible(catalogues[i][a], catalogues[j][b], tr):
                runs = [[v + 32 for v in shapes[i]], [tr[v] + 160 for v in shapes[j]],
                        list(low), [tr[v]+128 for v in high]]
                rows.append(dict(pair=[i, rank, j], map=list(tr[:32]), runs=runs))
    groups = symmetry_classes(rows)
    assert len(rows) == 2008 and len(groups) == 502 and all(len(g) == 4 for g in groups)
    representatives = [rows[group[0]]['runs'] for group in groups]
    return json.dumps(representatives, separators=(',', ':')).encode()


def classify(exe):
    shapes, pairs = short_pairs()
    catalogues, counts = zip(*(chamber(exe, p) for p in shapes))
    profiles = []
    maximal = []
    for i, rank, j, tr in pairs:
        for total in range(74,69,-1):
            profile = []
            for a in range(33,38):
                b = total - a
                if not 33 <= b <= 37:
                    continue
                count = 0
                for low, high in compatible(catalogues[i][a], catalogues[j][b], tr):
                    count += 1
                    if total >= 72:
                        runs = [[v + 32 for v in shapes[i]], [tr[v] + 160 for v in shapes[j]],
                                list(low), [tr[v]+128 for v in high]]
                        check_runs(runs)
                        maximal.append(dict(pair=[i, rank, j], map=list(tr[:32]), runs=runs))
                if count:
                    profile.append([a, b, count])
            if profile:
                break
        assert profile and 70 <= total <= 72
        profiles.append(dict(pair=[i, rank, j], map=list(tr[:32]), maximum=total, counts=profile))
        print((i, rank, j), total, profile, flush=True)
    classes = symmetry_classes(maximal)
    assert max(row['maximum'] for row in profiles) == 72 and len(maximal) == 12
    reduced = sum71(shapes, pairs, catalogues)
    return dict(shapes=shapes, oriented_counts=list(counts), profiles=profiles,
                maximal=maximal, classes=classes, sum71_sha256=sha256(reduced).hexdigest()), reduced


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('enumerator', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record, reduced = classify(args.enumerator.resolve())
    if args.write:
        CENSUS.write_text(json.dumps(record, separators=(',', ':'))+'\n')
        CASES.write_bytes(gzip.compress(reduced, mtime=0))
    else:
        assert json.loads(CENSUS.read_bytes()) == record
        assert gzip.decompress(CASES.read_bytes()) == reduced
    print('Maximum configurations', len(record['maximal']), 'classes', record['classes'])
