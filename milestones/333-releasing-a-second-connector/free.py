"""Search every opposite site for the given list of longer-return supports."""
from argparse import ArgumentParser
from functools import partial
from itertools import groupby
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / '332-escaping-the-native-exchange-component'
sys.path.insert(0, str(PREVIOUS / 'target'))
import decision
from model import read, rebuild, save, encode, catalogue, dynamic_cut


def anchored(rows, minimum, *, connector, required):
    f, x, selectors, stats = encode(rows, minimum)
    parent = read(PREVIOUS / 'archive/witness-191-5f011d52cdb6.json')['vertices']
    blocks = [list(g) for _,g in groupby(parent, lambda v: v >> 8)]
    pins = blocks[connector] if connector else required
    for v in pins:
        f.clauses.append([x[v-256]] if v-256 in x else [])
    stats['retained_connector'] = pins
    return f, x, selectors, stats


def replay(row, work, checker):
    rows = catalogue(row['ids'],row['extensions'])
    build = partial(anchored,connector=row.get('connector'),required=row.get('required',[]))
    f, x, selectors, stats = build(rows,row['minimum'])
    for ring in row['cycle_cuts']:
        dynamic_cut(f,x,rows,selectors,ring)
    cnf = work/'case.cnf'
    assert f.save(cnf) == row['cnf_sha256']
    proof = HERE/'proofs'/row['proof']
    return rebuild.masks.p.check_proof(cnf,proof,checker)


def main():
    ap = ArgumentParser()
    ap.add_argument('--group', nargs='+', type=int, action='append')
    ap.add_argument('--connector', type=int, choices=[1,3,5])
    ap.add_argument('--required', type=int, nargs='+',default=[])
    ap.add_argument('--replay', action='store_true')
    ap.add_argument('--levels', nargs='+', type=int, default=[192])
    ap.add_argument('--seconds', type=float, default=15)
    ap.add_argument('--seed', type=int, default=333)
    ap.add_argument('--find', action='store_true')
    args = ap.parse_args()
    decision.HERE = HERE
    assert not (args.connector and args.required)
    if args.connector or args.required:
        decision.encode = partial(anchored,connector=args.connector,required=args.required)
    ledger = HERE / 'results.json'
    rows = read(ledger) if ledger.exists() else []
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        checker = None if args.find else rebuild.masks.compilers(work)
        if args.replay:
            for row in rows:
                if row['status']=='excluded':
                    print(row['cnf_sha256'],replay(row,work,checker[0]),flush=True)
            return
        for level in args.levels:
            for group in args.group:
                ruled_out = {i for row in rows if row['status']=='excluded' and
                             row['minimum']<=level and row.get('connector') in (None,args.connector)
                             and set(row.get('required',[]))<=set(args.required)
                             for i in row['ids']}
                ids = sorted(set(group)-ruled_out)
                if not ids or any(r['status']=='witness' and r['long_index'] in ids
                                  and r['edges']>=level and r.get('connector')==args.connector
                                  and set(args.required)<=set(r.get('required',[]))
                                  for r in rows):
                    continue
                print(ids,level,flush=True)
                result = decision.solve(ids,[42],level,args.seconds,args.seed,work,checker)
                result['connector'] = args.connector
                result['required'] = args.required
                rows.append(result)
                save(ledger,rows)
                print(result['status'],result.get('edges'),result.get('compressed_bytes'),flush=True)
                if result.get('edges',0)>=192:
                    return


if __name__ == '__main__':
    main()
