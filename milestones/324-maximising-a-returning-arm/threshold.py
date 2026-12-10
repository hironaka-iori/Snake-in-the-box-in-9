"""Optimise the length with an exact native occupancy and freely chosen other facet."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
GEOMETRY = HERE.parent / '323-return-at-91' / 'native'
sys.path.insert(0, str(GEOMETRY))
from geometry import M, chart_key, charts, pieces, read, runs, save
sys.path.insert(0, str(HERE.parent / '322-shortening-the-retained-arm' / 'windows'))
from facets import G, interval, rebuild, returns
from return_search import short_cycles


def complete_window(label):
    donor, offset, edges = map(int, label.split('-'))
    origin, = [r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']
               if r['donor_index'] == donor]
    core = tuple(origin[offset:offset+edges+1])
    masks = {}
    for grown in runs(core):
        for chart in charts(grown, False):
            main, other, _ = chart_key(chart)
            identity = sha256(bytes(sorted(main+other))).hexdigest()[:24]
            masks[identity] = dict(run=list(main),other=list(other))
    return masks


def formula(row, minimum, majority, cycles):
    main = row['run']
    fixed = set(main + row['other'])
    comps = [main, *pieces(set(row['other']))]
    returning, = [c for c in comps[1:] if len(c) >= 3]
    degree = {v: sum((v ^ (1 << b)) in fixed for b in range(8)) for v in fixed}
    f = G.Formula()
    far = {v: f.variable() for v in range(256) if degree.get(v, 0) < 2}
    tip = {v: f.variable() for v in far}
    for c in comps:
        f.clauses.append([far[v] for v in sorted({c[0], c[-1]})])
    for v in (returning[0], returning[-1]):
        f.clauses.append([far[v]])
    singleton = sum(d == 0 for d in degree.values())
    native_ends = [-far[v] for v in sorted(fixed) if degree[v] == 1]
    f.exactly(list(tip.values()) + native_ends, 2 - singleton)
    for v, x in far.items():
        neighbours = [far[w] for b in range(8) if (w := v ^ (1 << b)) in far]
        native = int(v in fixed)
        t = tip[v]
        f.clauses.append([-t, x])
        G.bounds(f, neighbours, 1-native, 2-native, [-x])
        G.bounds(f, neighbours, 0, 1-native, [-t])
        G.bounds(f, neighbours, 2-native, len(neighbours), [-x, t])
    for q in (0, 1):
        need = (minimum + 1) // 2 + int(minimum % 2 == 0 and q == majority)
        need -= sum(v.bit_count() % 2 == q for v in fixed)
        side = [x for v, x in far.items() if (v.bit_count()+1) % 2 == q]
        f.at_most([-x for x in side], len(side)-need)
    G.face_bounds(f, far)
    returns.face_four(f, far, fixed)
    for cycle in cycles:
        ring = set(cycle)
        assert len(ring) == len(cycle) and all(len(set(interval.N[v]) & ring) == 2 for v in ring)
        if all(v-256 in far for v in ring if v >= 256):
            f.clauses.append([-far[v-256] for v in sorted(ring) if v >= 256])
    return f, far


def decide(row, target, q, scratch, checkers, seconds, seed):
    fixed = set(row['run'] + row['other'])
    returned, = [c for c in pieces(set(row['other'])) if len(c) >= 3]
    rings = short_cycles(row['run'], returned)
    cuts = []
    begin = monotonic()
    while True:
        f, far = formula(row, target, q, rings + cuts)
        cnf, trace = scratch/'threshold.cnf', scratch/'raw.lrat'
        h = f.save(cnf)
        trace.unlink(missing_ok=True)
        record = dict(minimum=target, majority=q, initial_rings=rings, cycle_cuts=cuts,
                      clauses=len(f.clauses), cnf_sha256=h, seconds=seconds, seed=seed)
        try:
            result = subprocess.run([str(G.SOLVER), '-q', f'--seed={seed}', '--lrat', '--no-binary',
                                     str(cnf), str(trace)], capture_output=True,
                                    timeout=max(.02, seconds-(monotonic()-begin)))
        except subprocess.TimeoutExpired:
            return dict(**record, status='open')
        if result.returncode == 20:
            assert b's UNSATISFIABLE' in result.stdout
            archive = rebuild.masks.p.joins.archive
            orig, hints, trimmed = scratch/'original.gz', scratch/'hints.bin', scratch/'trimmed.lrat'
            archive(trace, orig)
            subprocess.run([str(checkers[1]), str(len(f.clauses)), str(orig), str(hints), str(trimmed)],
                           check=True, capture_output=True, timeout=65)
            hints.unlink()
            dest = HERE/'proofs'/(h+'.lrat.gz')
            dest.parent.mkdir(exist_ok=True)
            raw_hash = archive(trimmed, dest)
            replay = rebuild.masks.p.check_proof(cnf, dest, checkers[0])
            return dict(**record, status='excluded', proof=dest.name, raw_sha256=raw_hash, replay=replay)
        if result.returncode != 10 or b's SATISFIABLE' not in result.stdout:
            raise RuntimeError((result.returncode, result.stderr))
        values = {int(z) for line in result.stdout.splitlines() if line.startswith(b'v ')
                  for z in line.split()[1:]}
        selected = fixed | {v+256 for v,x in far.items() if x in values}
        path, extra = interval.walk(selected)
        if extra:
            cuts.extend(extra)
            continue
        assert len(path) == len(set(path)) == len(selected) and len(path)-1 >= target
        assert all(((u^v).bit_count()==1) == (j==i+1)
                   for i,u in enumerate(path) for j,v in enumerate(path) if j>i)
        assert {v for v in path if v < 256} == fixed
        snippet = [returned[0]+256,*returned,returned[-1]+256]
        assert any(path[i:i+len(snippet)] in (snippet,snippet[::-1]) for i in range(len(path)))
        if len(path)-1 >= 192:
            save(HERE/'longer-snake.json', dict(edges=len(path)-1,vertices=path))
        return dict(**record, status='witness', vertices=path, edges=len(path)-1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--window', default='59-5-91')
    parser.add_argument('--targets', type=int, nargs='+', required=True)
    parser.add_argument('--seconds', type=int, default=5)
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--mask')
    parser.add_argument('--skip-inferred', action='store_true')
    parser.add_argument('--until', default='23:59:59')
    args = parser.parse_args()
    masks = complete_window(args.window)
    save(HERE/('native-'+args.window+'.json'),masks)
    dest = HERE/'thresholds.json'
    rows = read(dest) if dest.exists() else {}
    with TemporaryDirectory() as directory:
        scratch = Path(directory)
        checkers = rebuild.masks.compilers(scratch)
        for target in args.targets:
            for mask in masks:
                if args.mask and args.mask != mask:
                    continue
                ledger = rows.setdefault(mask, {})
                if args.skip_inferred:
                    if any(r.get('edges',0) >= target for r in ledger.values()):
                        continue
                    upper = {r['minimum'] for r in ledger.values() if r['status']=='excluded'}
                    if any(k <= target and all(ledger.get(f'{k}-{p}',{}).get('status')=='excluded'
                           for p in ([0,1] if k%2==0 else [0])) for k in upper):
                        continue
                for q in ([0,1] if target%2==0 else [0]):
                    key = f'{target}-{q}'
                    old = ledger.get(key, {})
                    if old.get('status') in ('excluded','witness'):
                        continue
                    if old.get('seed')==args.seed and old.get('seconds',0)>=args.seconds:
                        continue
                    now = datetime.now(timezone.utc)
                    stop = datetime.combine(now.date(),datetime.strptime(args.until,'%H:%M:%S').time(),
                                            tzinfo=timezone.utc)
                    remaining = (stop-now).total_seconds()
                    if remaining < 2:
                        return
                    row = decide(masks[mask],target,q,scratch,checkers,min(args.seconds,remaining-1),args.seed)
                    ledger[key] = row
                    save(dest,rows)
                    print(mask,key,row['status'],row.get('edges',''),flush=True)
                    if row.get('edges',0)>=192:
                        return


if __name__ == '__main__':
    main()
