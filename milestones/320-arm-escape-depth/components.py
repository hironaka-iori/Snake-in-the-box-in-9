"""Connectivity as a function of the minimum admissible edge length."""
from array import array
from collections import Counter, defaultdict, deque
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '319-regrowing-reconstructed-arms'))
from regrow import CSC, checked, decode, encode, source


class WordIndex:
    def __init__(self, stream, positions):
        self.stream = stream
        self.positions = positions

    def __len__(self):
        return len(self.positions)

    def __getitem__(self, index):
        self.stream.seek(self.positions[index])
        return self.stream.readline().strip().decode()


def apply_move(word, move):
    vertices = decode(word)
    if move == 'L':
        return vertices[1:]
    if move == 'R':
        return vertices[:-1]
    _, k, a, b = move.split(',')
    k, a, b = map(int, (k, a, b))
    centre = vertices[k]
    mask = (1 << a) | (1 << b)
    for j in range(k + 1, len(vertices)):
        d = vertices[j] ^ centre
        if ((d >> a) ^ (d >> b)) & 1:
            vertices[j] ^= mask
    return vertices


def spanning_paths(forest, examples, keys):
    """Extract paths for selected record pairs using a compact forest index."""
    head = array('i', [-1]) * len(keys)
    other = array('i')
    link = array('i')
    edge_offset = array('I')
    with forest.open('rb') as stream:
        while True:
            offset = stream.tell()
            row = stream.readline()
            if not row:
                break
            left, right, move = row.split()
            left, right = int(left), int(right)
            for a, b in ((left, right), (right, left)):
                link.append(head[a])
                head[a] = len(other)
                other.append(b)
                edge_offset.append(offset)
        for ex in examples:
            start, goal = ex.pop('ledger_ids')
            previous = {start: -1}
            queue = deque([start])
            while goal not in previous:
                vertex = queue.popleft()
                i = head[vertex]
                while i != -1:
                    nbr = other[i]
                    if nbr not in previous:
                        previous[nbr] = i
                        queue.append(nbr)
                    i = link[i]
            chain = []
            v = goal
            while v != start:
                i = previous[v]
                stream.seek(edge_offset[i])
                a, b, raw = stream.readline().decode().split()
                a, b = int(a), int(b)
                move_vertices = apply_move(keys[a], raw)
                checked(move_vertices, 9)
                if encode(move_vertices) != keys[b]:
                    raise ValueError('Saved attaining move produces a different shape')
                chain.append(dict(from_id=other[i ^ 1], to_id=v, native_move=raw,
                                  native_source=a, native_target=b))
                v = other[i ^ 1]
            chain.reverse()
            sequence = [start] + [edge['to_id'] for edge in chain]
            ex['moves'] = chain
            ex['minimum_attained'] = min(len(keys[v]) for v in sequence)
            if ex['minimum_attained'] != ex['threshold']:
                raise ValueError('Attaining path misses its claimed threshold')


def main(path):
    compact = path.name.endswith('.moves.gz')
    base = path.name.removesuffix('.moves.gz' if compact else '.txt.gz')
    report = json.loads(path.with_name(base + '.json').read_bytes())
    if report['dimension'] != 9 or report['capped'] or report['found']:
        raise ValueError('Need an exhaustive nine-cube catalogue')
    raw_hash = sha256()
    ids_by_record = {encode(p): i for i, p in enumerate(source('records', 0, 131)[2])}
    record_ids, top_ids = [], []
    with TemporaryDirectory() as raw:
        temp = Path(raw)
        inputs, output, exe = temp/'words', temp/'out', temp/'components.exe'
        positions = array('I')
        if compact:
            from moves import unpack
            with inputs.open('wb') as stream:
                receipt = unpack(path, stream)
            if receipt != json.loads(path.with_name(base+'.digest.json').read_bytes()):
                raise ValueError('Packed word sequence differs from published digest')
        else:
            with inputs.open('wb') as stream, gzip.open(path, 'rb') as ledger:
                for line in ledger:
                    raw_hash.update(line)
                    stream.write(line.split()[-1]+b'\n')
        with inputs.open('rb') as stream:
            pos = 0
            for i, line in enumerate(stream):
                key = line.strip()
                if len(key) == 191:
                    top_ids.append(i)
                    record_ids.append(ids_by_record[key.decode()])
                positions.append(pos)
                pos += len(line)
        if len(record_ids) != len(set(record_ids)):
            raise ValueError('Repeated record id')
        by_archive_id = dict(zip(record_ids, top_ids))
        subprocess.run([CSC, '/nologo', '/optimize+', f'/out:{exe}', HERE/'Components.cs'], check=True)
        subprocess.run([str(exe), str(inputs), str(output), '9', str(len(positions))], check=True)
        levels = []
        examples = []
        old_group = {r: r for r in record_ids}
        for line in output.with_suffix('.levels').read_text().splitlines():
            floor, *leaders = map(int, line.split())
            groups = defaultdict(list)
            for r, leader in zip(record_ids, leaders, strict=True):
                groups[leader].append(r)
            groups = sorted((sorted(g) for g in groups.values()),
                            key=lambda g: (-len(g), g))
            new_pairs = 0
            example = None
            for group in groups:
                for ix, a in enumerate(group):
                    for b in group[ix + 1:]:
                        if old_group[a] != old_group[b]:
                            new_pairs += 1
                            if example is None:
                                example = (a, b)
            if example:
                a, b = example
                examples.append(dict(threshold=floor, records=list(example),
                                     ledger_ids=[by_archive_id[a], by_archive_id[b]]))
            levels.append(dict(floor=floor, components=len(groups), groups=groups,
                               size_multiplicities=dict(Counter(map(len,groups))),
                               newly_connected_pairs=new_pairs))
            old_group = {r: group[0] for group in groups for r in group}
        with inputs.open('rb') as stream:
            spanning_paths(output.with_suffix('.forest'), examples, WordIndex(stream, positions))
        dest = HERE / ('components-' + base)
        with output.with_suffix('.forest').open('rb') as stream, \
                gzip.GzipFile(dest.with_suffix('.forest.gz'), 'wb', mtime=0) as zipped:
            shutil.copyfileobj(stream, zipped)
        result = dict(ledger=path.name, uncompressed_ledger_sha256=None if compact else raw_hash.hexdigest(),
                      shapes=len(positions), archive_records=record_ids, levels=levels, examples=examples)
        dest.with_suffix('.json').write_text(json.dumps(result, separators=(',',':'))+'\n')
        for level in levels:
            print(level['floor'], level['components'], level['size_multiplicities'],
                  level['newly_connected_pairs'])
        print('Attaining chains', [(x['threshold'], x['records'], len(x['moves'])) for x in examples])


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
