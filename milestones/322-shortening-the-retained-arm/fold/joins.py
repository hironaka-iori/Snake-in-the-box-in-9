"""Enumerate rooted relative isometries and independently replay retained lifts."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from folded_lift import check_path, lift

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
sys.path.insert(0, str(M / '313-three-coordinate-intervals/ports'))
from ports import CSC, source


def decode(word):
    path = [0]
    for bit in word:
        path.append(path[-1] ^ (1 << bit))
    return path


def word(path):
    mapping = {}
    return bytes(mapping.setdefault((v ^ w).bit_length() - 1, len(mapping))
                 for v, w in zip(path, path[1:]))


def paths(bank):
    donors = [r['path'] for r in
              json.loads((M / '248-rooted-arm-capacity/parents.json').read_bytes())['rows']]
    if bank != 'twelve':
        classified = json.loads((M / '276-partners-of-optimal-arms/input-arms.json').read_bytes())
        donors += [row['path'] for row in classified['classification'].values()]
        # Include both actual projected arms of every archived single-crossing path.
        for p in source('records', 0, 131)[2]:
            transitions = [v ^ w for v, w in zip(p, p[1:])]
            for bit in range(9):
                if transitions.count(1 << bit) == 1:
                    j = transitions.index(1 << bit)
                    donors.extend(decode(word(piece)) for piece in [p[:j+1], p[j+1:]])
    if bank == 'wide':
        archive = M / '267-fixed-arm-extensions/donor-paths.json.gz'
        donors += [decode(bytes.fromhex(k)) for k, _ in json.loads(gzip.decompress(archive.read_bytes()))
                   if len(k) >= 192]
    return donors


def windows(donors, edges):
    bank = set()
    for path in donors:
        for i in range(len(path)-edges):
            piece = path[i:i+edges+1]
            bank.update([word(piece), word(piece[::-1])])
    return [decode(k) for k in sorted(bank)]


def run(bank, length_a, bridge, length_b):
    stem = f'joins-{bank}-{length_a}-{bridge}-{length_b}'
    donors = paths(bank)
    left, right = [windows(donors, e) for e in (length_a, length_b)]
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        for name, arms in [('a',left), ('b',right)]:
            (d / name).write_text('\n'.join(','.join(map(str,v)) for v in arms))
        exe = d / 'joins.exe'
        subprocess.run([CSC, '/nologo','/optimize+',f'/out:{exe}', HERE/'Fold.cs'],check=True)
        res = subprocess.check_output(list(map(str,[exe,d/'a',d/'b',bridge,d/'out'])),text=True)
        witnesses = []
        for line in (d/'out').read_text().splitlines():
            ai, bi, permutation, axis, connector, vertices = line.split()
            sites=list(map(int,connector.split(',')))
            offset=sites[-1]
            perm = list(map(int,permutation.split(',')))
            b = [int(offset) ^ sum(1 << p for k,p in enumerate(perm) if x>>k&1)
                 for x in right[int(bi)]]
            w = left[int(ai)][::-1] + sites[1:-1] + b[0 if bridge else 1:]
            p, assignments = lift(w,8,int(axis))
            native = list(map(int,vertices.split(',')))
            assert len(w)-1 == length_a+length_b+bridge and assignments
            assert [v%256 ^ ((1<<int(axis))*(v>>8)) for v in native] == w
            check_path(native,9)
            check_path(p,9)
            witnesses.append(dict(axis=int(axis),connector=sites,offset=int(offset),walk=w,vertices=native,
                                  sheet_assignments=assignments))
    permutations, candidates, successes = map(int,res.split())
    assert permutations == 40320
    result = dict(bank=bank, edges=length_a+length_b+bridge, arm_edges=[length_a,length_b],
                  bridge=bridge, rooted_arm_counts=[len(left),len(right)],permutations=permutations,
                  labelled_cases=len(left)*len(right)*permutations*8*(8**bridge),
                  passing_split_contact=candidates, liftable_cases=successes,witnesses=witnesses)
    (HERE/(stem+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print({k:v for k,v in result.items() if k!='witnesses'},flush=True)


if __name__ == '__main__':
    run(sys.argv[1], *map(int,sys.argv[2:]))
