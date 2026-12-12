"""Check completions of the four-path configurations with no prescribed crossings."""
import argparse
from collections import defaultdict
import gzip
from hashlib import sha256
import json
from pathlib import Path

from chambers import CASES, CENSUS, check_runs, symmetry_classes
from solve import choices, cut_cycle, decide, encode, run, verify

HERE = Path(__file__).resolve().parent


def cases(total):
    record = json.loads(CENSUS.read_bytes())
    if total == 72:
        maximal = record['maximal']
        assert symmetry_classes(maximal) == record['classes']
        return [maximal[orbit[0]]['runs'] for orbit in record['classes']]
    assert total == 71
    compressed = gzip.decompress(CASES.read_bytes())
    assert sha256(compressed).hexdigest() == record['sum71_sha256']
    return json.loads(compressed)


def batches(total):
    rows = cases(total)
    assert len(rows) == (4 if total == 72 else 502)
    bundles = defaultdict(list)
    for i, row in enumerate(rows):
        assert len(check_runs(row)) == 30 + total
        tips = tuple((p[0], p[-1]) for p in row)
        bundles[tips].append(i)
    assert len(bundles) == (4 if total == 72 else 178)
    base = {i: row[:3] for i, row in enumerate(rows)}
    paths = [row[3] for row in rows]
    return list(bundles.values()), base, paths


def witness(path, base, paths, index):
    verify(path)
    needed, extras, opposite = choices(index, paths, True, base)
    assert needed <= set(path) <= needed | extras | opposite
    return len(path)-1


def check(row, ids, base, paths, cadical):
    assert row['ids'] == ids and row['placements'] == len(ids)
    path = paths[ids[0]]
    assert row['tips'] == [path[0], path[-1]]
    if row['status'] == 'SAT':
        assert row['index'] in ids
        length = witness(row['path'], base, paths, row['index'])
        assert length == row['length'] and length >= row['target']
        return
    assert row['status'] == 'UNSAT' and row['lrat'] > 0 and row['drat'] > 0
    f, x, _, adj = encode(ids, row['target'], paths=paths, free=True, base=base)
    for ring in row['cuts']:
        cut_cycle(f, x, adj, ring)
    assert row['variables'] == f.n and row['clauses'] == len(f.clauses)
    dimacs = f.dimacs()
    assert sha256(dimacs).hexdigest() == row['sha256']
    if cadical:
        model, stats = run(cadical, dimacs)
        assert model is None
        print(ids, stats, flush=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('total', choices=[71, 72], type=int)
    p.add_argument('--cadical')
    p.add_argument('--out', type=Path)
    p.add_argument('--replay', type=Path)
    p.add_argument('--goal', type=int)
    p.add_argument('--shard', type=int, nargs=2, default=(0, 1))
    args = p.parse_args()
    start, step = args.shard
    assert 0 <= start < step
    groups, base, paths = batches(args.total)
    if args.replay:
        rows = [json.loads(s) for s in args.replay.read_text().splitlines()]
        assert [row['batch'] for row in rows] == list(range(len(groups)))
        assert all(row['total'] == args.total for row in rows)
        if args.total == 72:
            examples = json.loads((HERE / 'witnesses72.json').read_bytes())
            maxima = [witness(path, base, paths, i) for i, path in enumerate(examples)]
            assert maxima == [176, 176, 175, 179]
            assert all(row['status'] == 'UNSAT' and row['target'] == maximum + 1
                       for row, maximum in zip(rows, maxima))
            print('Verified witnesses', maxima)
        if args.goal is not None:
            assert all(row['status'] == 'UNSAT' and row['target'] <= args.goal for row in rows)
        for i in range(start, len(groups), step):
            check(rows[i], groups[i], base, paths, args.cadical)
        print('Verified formulas', len(range(start, len(groups), step)),
              'largest target', max(row['target'] for row in rows))
        return
    assert args.goal is not None and args.cadical
    done = set()
    if args.out and args.out.exists():
        for s in args.out.read_text().splitlines():
            row = json.loads(s)
            assert row['target'] == args.goal and row['total'] == args.total
            assert row['ids'] == groups[row['batch']]
            done.add(row['batch'])
    for i in range(start, len(groups), step):
        if i in done:
            continue
        ids = groups[i]
        row = decide(ids, args.goal, args.cadical, paths=paths, free=True, base=base)
        row.update(batch=i, total=args.total, ids=ids)
        line = json.dumps(row, separators=(',', ':'))
        print(line, flush=True)
        if args.out:
            with args.out.open('a') as f:
                print(line, file=f)


if __name__ == '__main__':
    main()
