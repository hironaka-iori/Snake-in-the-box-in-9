"""Regenerate formula digests, validate all cycle cuts, and optionally re-prove UNSAT."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from solve import catalogue, cut_cycle, encode, groups, run


def replay(file, cadical=None, tips=None, shard=(0, 1)):
    record = json.loads(file.read_bytes())
    paths = catalogue(record['length'])
    families = groups(paths)
    if 'only' in record:
        pair = tuple(record['only'])
        families = {pair: families[pair]}
    if tips is not None:
        assert tips in families
    rows = record['results']
    assert [tuple(row['tips']) for row in rows] == list(families)
    start, step = shard
    assert 0 <= start < step
    cases = supports = checks = 0
    for n, row in enumerate(rows):
        pair = tuple(row['tips'])
        ids = families[pair]
        assert row['status'] == 'UNSAT' and row['target'] == record['target']
        assert row['placements'] == len(ids) and row['lrat'] > 0 and row['drat'] > 0
        if n % step != start or (tips is not None and pair != tips):
            continue
        f, x, _, adj = encode(ids, row['target'], paths=paths, free=record['free'])
        for ring in row['cuts']:
            cut_cycle(f, x, adj, ring)
        assert (row['variables'], row['clauses']) == (f.n, len(f.clauses))
        dimacs = f.dimacs()
        assert sha256(dimacs).hexdigest() == row['sha256']
        cases += 1
        supports += len(ids)
        if cadical:
            model, stats = run(cadical, dimacs)
            assert model is None
            print(pair, stats, flush=True)
            checks += 1
    print(file.name, 'matching formulas', cases, 'long paths', supports,
          'fresh checked refutations', checks)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('file', type=Path)
    parser.add_argument('--cadical')
    parser.add_argument('--tips', type=int, nargs=2)
    parser.add_argument('--shard', type=int, nargs=2, default=(0, 1))
    args = parser.parse_args()
    replay(args.file, args.cadical, tuple(args.tips) if args.tips else None, args.shard)
