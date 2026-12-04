"""Close donor paths under end moves, transpositions and single-site exchanges."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / '320-arm-escape-depth'
sys.path.insert(0, str(HERE.parent / '319-regrowing-reconstructed-arms'))
from regrow import CSC, checked, encode, decode, source


def rebuilt(vertices, removed, new, dim):
    available = set(vertices)
    available.remove(vertices[removed])
    if new in available:
        raise ValueError('New vertex already present')
    available.add(new)
    neighbours = {v: [v ^ (1 << i) for i in range(dim) if v ^ (1 << i) in available]
                  for v in available}
    tips = [v for v, adjacent in neighbours.items() if len(adjacent) == 1]
    if len(tips) != 2:
        raise ValueError('Expected two tips')
    q = [tips[0]]
    previous = None
    while len(q) < len(available):
        u = q[-1]
        v, = (v for v in neighbours[u] if v != previous)
        previous = u
        q.append(v)
    return q


def witness_rows(path, selected, dim):
    # Parent indices always decrease, so read only the rows a witness needs.
    by_id = {}
    pending = set(selected)
    while pending:
        layer = set(pending)
        pending.clear()
        with gzip.open(path, 'rt') as stream:
            for i, line in enumerate(stream):
                if i not in layer:
                    continue
                parent, move, word = line.split()
                by_id[i] = (int(parent), move, word)
                if int(parent) >= 0 and int(parent) not in by_id:
                    pending.add(int(parent))
                layer.remove(i)
                if not layer:
                    break
    for child, (par, move, word) in by_id.items():
        q = decode(word)
        checked(q, dim)
        if par == -1:
            continue
        p = decode(by_id[par][2])
        if move.startswith('x'):
            removed, new = map(int, move[1:].split(','))
            p = rebuilt(p, removed, new, dim)
        elif move.startswith('t'):
            p = p[1:] if move == 't0' else p[:-1]
        elif move.startswith('e'):
            side, axis = map(int, move[1:].split(','))
            p = p+[p[-1] ^ (1 << axis)] if side else [p[0] ^ (1 << axis)]+p
        elif move.startswith('p'):
            cut, mask = map(int, move[1:].split(','))
            axes = [j for j in range(dim) if mask & (1 << j)]
            a,b = axes
            for j in range(cut+1, len(p)):
                delta = p[j] ^ p[cut]
                if ((delta >> a) ^ (delta >> b)) & 1:
                    p[j] ^= mask
        else:
            raise ValueError(move)
        if encode(p) != word:
            raise ValueError((child, move))
    return by_id


def main(bank, floor, cap, harvest=False):
    records = source('records', 0, 131)[2]
    near = source('near190', 0, 1042)[2]
    dim, target = 9, 192
    if bank == 'bank':
        seeds = records + near
    elif bank == 'small':
        seeds = records[-4:]
    elif bank == 'extended':
        import runpy
        prev = HERE.parent/'316-reorienting-an-interval/inverse-records-0-131-donors.jsonl.gz'
        with gzip.open(prev,'rt') as stream:
            inverse = [json.loads(line)['donor'] for line in stream]
        seeds = records + near + source('pool189',0,3754)[2] + inverse
        if floor <= 188:
            seeds += source('pool188',0,6558)[2]
    elif bank == 'eight':
        rows = json.loads((HERE.parent/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
        seeds = [r['path'] for r in rows if r['edges']==98]
        dim, target = 8, 99
    else:
        raise ValueError(bank)
    archive = set(map(encode, records + near)) if dim == 9 else set()
    seed_words = list(dict.fromkeys(encode(p) for p in seeds if len(p) > floor))
    stem = f'{bank}-{floor}-{cap}'+('-harvest' if harvest else '')
    with TemporaryDirectory() as raw:
        tmp = Path(raw)
        base, kernel, exe, inp, ledger = [tmp / f for f in
            ('Boundary.cs','Exchange.cs','exchange.exe','seed.gz','ledger.gz')]
        text = (PREVIOUS/'Boundary.cs').read_text()
        assert text.count('int[] ranges=new int[m+2];') == 1
        base.write_text(text.replace('class Boundary {','partial class Boundary {')
                        .replace('int[] ranges=new int[m+2];',
                                 'Exchanges(p,m); int[] ranges=new int[m+2];'))
        kernel.write_bytes((HERE/'Exchange.cs').read_bytes())
        with gzip.open(inp, 'wt') as out:
            for w in seed_words:
                out.write('-1 seed '+w+'\n')
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',str(base),str(kernel)],check=True)
        totals = subprocess.check_output(list(map(str,[exe,inp,ledger,dim,floor,target,cap,0])),text=True).split()
        counts, outside = Counter(),Counter()
        examples = {}
        eight96 = {}
        outside189 = []
        if harvest:
            prior = {encode(q) for q in source('pool189',0,3754)[2]}
            if len(prior) != 3754:
                raise ValueError('Unexpected reference catalogue')
        if dim == 8:
            wanted = {encode(r['path']):r['donor_index'] for r in rows if r['edges']==96}
        digest = sha256()
        with gzip.open(ledger, 'rb') as stream:
            for i, line in enumerate(stream):
                digest.update(line)
                parent, move, word = line.decode().split()
                length = len(word)
                counts[length] += 1
                if dim == 9 and length >= 190 and word not in archive:
                    outside[length] += 1
                    if length not in examples:
                        examples[length] = i
                if dim == 8 and word in wanted:
                    eight96[wanted[word]] = i
                if harvest and length == 189 and word not in prior:
                    outside189.append(word)
                    if 189 not in examples:
                        examples[189] = i
        if harvest:
            for word in outside189:
                q = decode(word)
                selected = set(q)
                if len(q) != 190 or len(selected) != 190:
                    raise ValueError('Repeated site in a harvested path')
                for j, x in enumerate(q):
                    contacts = {x^(1<<b) for b in range(dim) if x^(1<<b) in selected}
                    expected = set(q[max(0,j-1):j] + q[j+1:j+2])
                    if contacts != expected:
                        raise ValueError('Incorrect neighbours in a harvested path')
            packed = ('\n'.join(outside189)+'\n').encode('ascii') if outside189 else b''
            (HERE/(stem+'-outside189.txt.gz')).write_bytes(gzip.compress(packed,mtime=0))
        chains = witness_rows(ledger, list(examples.values())+list(eight96.values()), dim)
        seen = sum(counts.values())
        assert seen == int(totals[0])
        result = dict(bank=bank, dimension=dim, floor=floor, cap=cap, initial=len(seed_words),
                      shapes=seen, visited=int(totals[2]), capped=totals[6]=='True',
                      longer=totals[7]=='True', counts=counts, outside=outside, examples=examples,
                      outside_reference_189=len(outside189) if harvest else None,
                      reachable_designated_eight=eight96, checked_chains=chains,
                      ledger_sha256=digest.hexdigest(), native_sha256=sha256(
                          base.read_bytes()+kernel.read_bytes()).hexdigest())
        (HERE/(stem+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n')
        if dim == 9 and 192 in examples:
            (HERE/'longer-snake.json').write_text(json.dumps(dict(
                edges=192, vertices=decode(chains[examples[192]][2])))+'\n')
        print(stem, seen, 'capped', result['capped'], 'counts',counts,'outside',outside,
              'Q8 reference donors',sorted(eight96),'outside 189 bank',len(outside189) if harvest else None,flush=True)


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), '--harvest' in sys.argv[4:])
