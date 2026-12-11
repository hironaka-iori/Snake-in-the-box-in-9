"""Repair the opposite occupation of the marked path or a placed archive parent."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import groupby
from pathlib import Path
from time import monotonic
import gzip
import json
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / '329-moving-a-return-port'
sys.path.insert(0, str(PREVIOUS / 'repairs'))
from repair import check, compiler
from iterate import reconstruct


def read(path):
    return json.loads(path.read_bytes())


def write(path, obj):
    path.write_text(json.dumps(obj, separators=(',', ':'))+'\n', encoding='utf8', newline='\n')


def selected(data, short, state):
    runs = reconstruct(data, state)
    runs[4] = short
    native = set().union(*runs.values())
    ports = {256 + runs[i][j] for i in (2, 4) for j in (0, -1)}
    return native, ports


def accept(path, native, ports, state, origin):
    check(path)
    assert {v for v in path if v < 256} == native and ports <= set(path)
    digest = sha256(','.join(map(str, path)).encode()).hexdigest()[:12]
    dest = HERE / f'witness-{len(path)-1}-{digest}.json'
    if not dest.exists():
        write(dest, dict(edges=len(path)-1, vertices=path, representative=state, parent=origin,
                         facet_run_lengths=[len(list(g))-1 for _,g in groupby(path,lambda v:v>>8)]))
    return dest.name


def repair(exe, fixed, old, target, omissions, phase, deadline):
    # Reorienting within a facet changes the order of branching, not the scope.
    shift = phase & 255
    fields = [0, target+1, omissions, len(fixed), len(old),
              *sorted(v ^ shift for v in fixed), *sorted(v ^ shift for v in old)]
    try:
        done = subprocess.run([str(exe)], input=(' '.join(map(str, fields))+'\n').encode(),
                              capture_output=True, check=True, timeout=deadline)
    except subprocess.TimeoutExpired:
        return 'open', [], []
    _, retained, added, branches, *path = map(int, done.stdout.split())
    return ('witness' if path else 'exhausted'), [v ^ shift for v in path], [retained, added, branches]


def main():
    ap = ArgumentParser()
    ap.add_argument('--source', choices=('marked', 'root', 'record73', 'exact189'), default='marked')
    ap.add_argument('--states', nargs='+', type=int, default=[21])
    ap.add_argument('--targets', nargs='+', type=int, default=[192, 184, 180, 175])
    ap.add_argument('--omissions', nargs='+', type=int, default=[2, 4, 6])
    ap.add_argument('--seconds', type=float, default=1.5)
    ap.add_argument('--seed', type=int, required=True)
    ap.add_argument('--resume', action='store_true')
    args = ap.parse_args()
    exe, fingerprint = compiler()
    data = json.loads(gzip.decompress((PREVIOUS/'geometry/iterations/records-any.json.gz').read_bytes()))
    short = read(PREVIOUS/'short-return-73.json')['groups']['13'][0]['vertices']
    sources = {'exact189':read(HERE/'sources/return-witness-189.json')['vertices'], 'marked':read(PREVIOUS/'longer-short-witness.json')['vertices'],
               'record73':read(PREVIOUS/'control/state73.json')['vertices'],
               'root':read(PREVIOUS/'geometry/catalogue.json')['records-any']['ordered_vertices']}
    source = sources[args.source]
    rng = random.Random(args.seed)
    ledger = []
    journal = HERE / f'repairs-{args.seed}.json'
    for state in args.states:
        native,ports = selected(data,short,state)
        old = {v for v in source if v >= 256}
        origin = args.source
        incumbent = 0
        if {v for v in source if v<256}==native and ports<=set(source):
            incumbent = len(source)-1
        if args.resume:
            starts = [read(f) | {'file': f.name} for f in HERE.glob('witness-*.json')]
            matching = [r for r in starts if r['representative']==state]
            if matching:
                best = max(matching, key=lambda r:r['edges'])
                old = {v for v in best['vertices'] if v >= 256}
                incumbent,origin = best['edges'],best['file']
        for target in args.targets:
            if target <= incumbent:
                continue
            for k in args.omissions:
                phase = rng.randrange(256)
                start = monotonic()
                result,path,counts = repair(exe,native|ports,old,target,k,phase,args.seconds)
                row = dict(state=state,origin=origin,target=target,omissions=k,translation=phase,
                           status=result,counts=counts,elapsed=round(monotonic()-start,3))
                if path:
                    assert len(path)-1>=target and len(old-set(path))<=k
                    row['file']=accept(path,native,ports,state,origin)
                    row['edges']=len(path)-1
                    incumbent,origin=len(path)-1,row['file']
                    old={v for v in path if v>=256}
                    print(state,target,k,row['edges'],row['file'],flush=True)
                ledger.append(row)
                write(journal,dict(search_sha256=fingerprint,seconds=args.seconds,rows=ledger))
                if incumbent>=192:
                    return
                if path:
                    break


if __name__ == '__main__':
    main()
