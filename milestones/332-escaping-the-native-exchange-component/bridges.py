"""Keep the middle archive bridge and construct the other connectors and both tails."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import gzip
import json
import random


HERE = Path(__file__).resolve().parent
M = HERE.parent
PREVIOUS = M / '331-rebuilding-the-longer-return'
NEAR = [sum(1 << (v ^ (1 << d)) for d in range(8)) for v in range(256)]
ALL = (1 << 256) - 1


def checked(path):
    return len(set(path)) == len(path) and all(
        ((v ^ path[j]).bit_count() == 1) == (j == i + 1)
        for i, v in enumerate(path) for j in range(i + 1, len(path)))


def mask(vertices):
    return sum(1 << v for v in set(vertices))


class Limit(Exception):
    pass


def construct(native, archive, stem, flip, budget, seed, lower):
    # The ordered blocks include the two opposite crossing sites of every run.
    pieces = [[p[0]+256, *p, p[-1]+256] for p in native]
    pieces[0] += archive[2][1:stem]
    if pieces[0][-1] == pieces[1][0]:
        pieces[0].pop()
    middle = pieces[1] + archive[4][1:-1] + pieces[2]
    blocks = [pieces[0], middle, pieces[3]]
    required = set().union(*blocks)
    if len(required) != sum(map(len, blocks)) or any(not checked(p) for p in blocks):
        return 0, None, True
    gaps = [(blocks[0][-1], middle[0]), (middle[-1], blocks[-1][0])]
    contacts = {frozenset(pair) for pair in gaps}
    for i, p in enumerate(blocks):
        for q in blocks[i+1:]:
            if any((v ^ w).bit_count() == 1 and frozenset((v,w)) not in contacts for v in p for w in q):
                return 0, None, True
    ends = [blocks[0][0], blocks[-1][-1]]
    jobs = [*gaps, (ends[0], None), (ends[1], None)]
    order = [0,1,2,3] if not flip else [1,0,3,2]
    far = {v-256 for v in required if v >= 256}
    native_sites = {v for v in required if v < 256}
    free = ALL & ~mask(far | native_sites)
    allowed = []
    for x, y in jobs:
        sites = free
        for v in far - {x-256, None if y is None else y-256}:
            sites &= ~NEAR[v]
        allowed.append(sites)
    routes = [[], [], [], []]
    best, nodes = None, 0
    rng = random.Random(seed)
    # Different coordinate orderings produce different first completions under a node budget.
    reverse_bits = [rng.randrange(2) for _ in range(256)]

    def step(stage, occupied):
        nonlocal best, nodes
        if stage == 4:
            length = len(required) + sum(map(len, routes))
            if length - 1 > lower and (best is None or length > len(best)):
                best = (routes[2][::-1] + blocks[0] + routes[0] + middle +
                        routes[1] + blocks[2] + routes[3])
            return
        which = order[stage]
        x, y = jobs[which]
        path = routes[which]
        target = 0 if y is None else 1 << (y-256)

        def visit(v, available, touched):
            nonlocal nodes
            nodes += 1
            if nodes > budget:
                raise Limit
            if target and NEAR[v] & target:
                step(stage+1, occupied | touched)
                return
            # Both tails may stop at the initial port.
            if not target:
                step(stage+1, occupied | touched)
            choices = NEAR[v] & available
            remaining = available & ~NEAR[v]
            while choices:
                bit = 1 << (choices.bit_length()-1) if reverse_bits[v] else choices & -choices
                choices ^= bit
                w = bit.bit_length()-1
                path.append(w+256)
                visit(w, remaining, touched | bit | NEAR[w])
                path.pop()
        visit(x-256, allowed[which] & ~occupied, 0)

    complete = True
    try:
        step(0, 0)
    except Limit:
        complete = False
    if best is not None:
        assert checked(best)
    return nodes, best, complete


def main():
    ap = ArgumentParser()
    ap.add_argument('--extra', choices=['42', '193', 'both', 'none'], default='42')
    ap.add_argument('--budget', type=int, default=260000)
    ap.add_argument('--cases', type=int, default=140)
    ap.add_argument('--seed', type=int, required=True)
    ap.add_argument('--ids', type=int, nargs='*')
    args = ap.parse_args()
    archive = json.loads((M/'330-lengthening-two-returns/sources/return-witness-191-18.json').read_bytes())['vertices']
    archive = [list(g) for _, g in groupby(archive, lambda v: v >> 8)]
    longer = json.loads(gzip.decompress((PREVIOUS/'maximum-59.json.gz').read_bytes()))
    geometry = json.loads(gzip.decompress((PREVIOUS/'geometry/classification.json.gz').read_bytes()))
    a, b = json.loads((PREVIOUS/'census.json').read_bytes())['fixed']
    if args.extra in ('both','42'):
        a = [42] + a
    if args.extra in ('both','193'):
        b = [193] + b
    a = a[::-1]
    old = set(next(g['members'] for g in geometry['exchange_components']
                   if g['first'] == geometry['old_component']))
    eligible = [r['id'] for r in geometry['placements'] if r['id'] not in old and
                (193 not in b or 65 not in longer[r['id']])]
    preferred = [g['favourable_archive_representative'] for g in geometry['exchange_components']]
    rng = random.Random(args.seed)
    results, best = [], 0
    for k in range(args.cases):
        choices = (args.ids or ([i for i in preferred if i in eligible] if k%3 != 2 else eligible))
        i = choices[k%len(choices)] if k < len(choices) else rng.choice(choices)
        assert i in eligible
        # Prefer the orientation with a tail starting at or near the archived tip 26.
        p = min((longer[i], longer[i][::-1]), key=lambda w: (w[-1]^26).bit_count())
        if k%8 == 7:
            p = p[::-1]
        stem = rng.choice([1,8,14,18,21,23,24,25,26]) if k >= len(choices) else 24
        nodes, path, complete = construct([archive[1], b, a, p], archive, stem, k%2,
                                          args.budget, rng.randrange(2**30), best)
        row = dict(index=i,stem=stem,orientation=p[0],nodes=nodes,finished=complete)
        if path:
            best = len(path)-1
            file = 'bridge-'+str(best)+'-'+sha256(bytes(str(path),'ascii')).hexdigest()[:10]+'.json'
            (HERE/file).write_text(json.dumps(dict(vertices=path,edges=best,index=i,extension=args.extra,
                                    stem=stem,archive=18))+'\n',encoding='ascii',newline='\n')
            row.update(edges=best,file=file)
            print(args.extra,i,best,file,flush=True)
        results.append(row)
        (HERE/f'bridge-runs-{args.seed}.json').write_text(json.dumps(results,separators=(',',':'))+'\n',
                                                          encoding='ascii',newline='\n')
        if best >= 192:
            break


if __name__ == '__main__':
    main()
