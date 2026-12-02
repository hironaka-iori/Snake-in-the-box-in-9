"""Count centred four-vertex extensions and compare every allocation across both ends."""
import argparse
from collections import Counter
import csv
import gzip
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROUND = HERE.parent
LAST = ROUND.parent / "299-generated-facets"
ROOT = ROUND.parents[1]
sys.path.insert(0, str(LAST))
from extensions import parent_paths


def shape(path):
    def word(p):
        axes = {}
        return bytes(axes.setdefault(a ^ b, len(axes)) for a, b in zip(p, p[1:]))
    return min(word(path), word(path[::-1]))


def neighbours(n):
    return [sum(1 << (v ^ (1 << i)) for i in range(n)) for v in range(1 << n)]


def labels(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def two_steps(q, adjacent):
    occupied = sum(1 << v for v in q)
    unavailable = occupied
    for v in q:
        unavailable |= adjacent[v]
    def arms(tip):
        return [(v, adjacent[v] & ~unavailable) for v in labels(adjacent[tip] & ~occupied)
                if adjacent[v] & occupied == 1 << tip]
    left, right = arms(q[0]), arms(q[-1])
    pairs = set()
    independent = 0
    for a, b_choices in left:
        for c, d_choices in right:
            independent += b_choices.bit_count() * d_choices.bit_count()
            for b in labels(b_choices & ~d_choices):
                for d in labels(d_choices & ~b_choices):
                    pairs.add((b, a, c, d))
    return sorted([len(left), len(right)]), independent, pairs


def all_extensions(q, adj, visit):
    """Choose the number added on the left first; every embedded extension occurs once."""
    occupied = set(q)
    def advance(start, trail, limit, callback):
        callback()
        if len(trail) == limit:
            return
        tip = trail[-1] if trail else start
        for v in adj[tip] - occupied:
            if adj[v] & occupied != {tip}:
                continue
            occupied.add(v)
            trail.append(v)
            advance(start, trail, limit, callback)
            trail.pop()
            occupied.remove(v)
    left, right = [], []
    def supply_right():
        advance(q[-1], right, 4-len(left), lambda:visit(left, right))
    advance(q[0], left, 4, supply_right)


def archived_paths():
    with ZipFile(ROOT/"work/record_snakes.csv.zip") as z:
        rows = csv.DictReader(StringIO(z.read("snakes_dim9_190.csv").decode()))
        paths = [list(map(int, r["vertices"].split())) for r in rows]
    paths += [r["vertex_sequence"] for r in json.loads((ROOT/"work/bank9.json").read_bytes())]
    assert len(paths) == 1173
    return paths


def check_path(path, dimension):
    index={v:i for i,v in enumerate(path)}
    assert len(index)==len(path) and all(0<=v<1<<dimension for v in path)
    assert all((v^w).bit_count()==1 for v,w in zip(path,path[1:]))
    assert all(abs(i-index.get(v^(1<<a),i))<=1
               for i,v in enumerate(path) for a in range(dimension))


def joined_paths(file):
    # The ledger also contains every new facet. Read only the path array, one row at a time.
    decoder = json.JSONDecoder()
    with gzip.open(file, "rt", encoding="utf8") as lines:
        buffer = ""
        marker = '"paths":['
        while marker not in buffer:
            part = lines.read(65536)
            if not part:
                raise ValueError("Missing path array")
            buffer += part
        buffer = buffer.split(marker, 1)[1]
        index = 0
        while True:
            if not buffer:
                buffer = lines.read(65536)
                if not buffer:
                    raise ValueError("Truncated path array")
            if buffer[0] == "]":
                break
            if buffer[0] == ",":
                buffer = buffer[1:]
                continue
            try:
                row, end = decoder.raw_decode(buffer)
            except json.JSONDecodeError:
                part = lines.read(65536)
                if not part:
                    raise
                buffer += part
                continue
            assert row["edges"] == 188
            yield index, row["path"]
            index += 1
            buffer = buffer[end:]


def analyse(inputs, n, known, source, witnesses):
    adjacent = neighbours(n)
    direct_neighbours = [{v ^ (1 << i) for i in range(n)} for v in range(1 << n)]
    seen = set()
    counts, tip_counts, uncoupled, maxima, splits = (Counter() for _ in range(5))
    lengths, fresh = {}, {}
    direct_pairs = independent_pairs = 0
    examples = {}
    for i, q in inputs:
        key = shape(q)
        if key in seen:
            continue
        seen.add(key)
        tips, independent, pairs = two_steps(q, adjacent)
        tip_counts[",".join(map(str,tips))] += 1
        expected = set()
        max_length = len(q)-1
        def visit(left, right):
            nonlocal max_length
            if not left and not right:
                return
            path = left[::-1]+q+right
            length = len(path)-1
            max_length = max(max_length, length)
            word = shape(path)
            lengths.setdefault(length, set()).add(word)
            if word not in known and word not in fresh.setdefault(length,set()):
                fresh.setdefault(length, set()).add(word)
                check_path(path,n)
                record=dict(source=i,edges=length,left=left[:],right=right[:],path=path)
                witnesses.write((json.dumps(record,separators=(",",":"))+"\n").encode())
                if length >= len(q)+1 and length not in examples:
                    examples[length] = record
            if len(left) + len(right) == 4:
                splits[",".join(map(str,sorted([len(left),len(right)])))] += 1
            if len(left) == len(right) == 2:
                expected.add((left[1],left[0],right[0],right[1]))
        all_extensions(q,direct_neighbours,visit)
        assert expected == pairs
        assert not pairs or tips[0]
        assert len(pairs)<=independent
        if (q[0]^q[-1]).bit_count()>=6:
            assert len(pairs)==independent
        status=("no first pair" if not tips[0] else "no independent second pair" if not independent
                else "all second pairs conflict" if not pairs else "centred witness")
        counts[status] += 1
        uncoupled[",".join(map(str,[independent, len(pairs)]))] += 1
        direct_pairs += len(pairs)
        independent_pairs += independent
        maxima[max_length] += 1
    return dict(source=source,dimension=n,cores=len(seen),tip_counts=tip_counts,
                outcomes=counts,maxima_through_four_additions=maxima,
                prospective_and_compatible_pair_histogram=uncoupled,
                prospective_pairs=independent_pairs,compatible_pairs=direct_pairs,
                four_additions_by_unordered_split=splits,
                reached_shapes={k:len(v) for k,v in lengths.items()},
                outside_reference_shapes={k:len(v) for k,v in fresh.items()},
                outside_reference_examples=examples)


def run(mode,witnesses):
    if mode == "control":
        source = LAST.parent/"298-facet-reconstruction/conclusions.json"
        q = json.loads(source.read_bytes())["q8_control"]["path"]
        core=q[2:-2]
        _,_,pairs=two_steps(core,neighbours(8))
        assert (q[0],q[1],q[-2],q[-1]) in pairs
        data = analyse([(0,core)],8,{shape(q)},{"Carlson_98_file_sha256":sha256(source.read_bytes()).hexdigest()},witnesses)
        assert data["compatible_pairs"]>=1
    else:
        paths = archived_paths()
        known = {shape(q) for q in paths}
        known.update(bytes(k) for k in parent_paths())
        for file in [LAST/"g2-joins-189-0-12918-100000.json",*sorted((LAST/"generations").glob("level-*.json"))]:
            known.update(shape(r["path"]) for r in json.loads(file.read_bytes())["paths"])
        assert len(known)==3789
        if mode == "archive":
            data=analyse(((f"{i}/{j}",q[j:j+189]) for i,q in enumerate(paths) for j in range(len(q)-188)),
                         9,known,{"190_parents":1042,"191_parents":131,"windows":"all consecutive 188-edge windows"},witnesses)
        elif mode == "closure":
            sys.path.insert(0,str(ROUND))
            from descend import old
            sites,parents=old.closure()
            assert len(parents)==len(known)==3789
            source=dict(parent_shapes=len(known),facet_sha256=old.stamp(sites),
                        parent_words_sha256=sha256(b"\n".join(sorted(known))).hexdigest(),
                        windows="all consecutive 188-edge windows of the closed family")
            windows=((f"{i}/{j}",q[j:j+189]) for i,q in enumerate(parents) for j in range(len(q)-188))
            data=analyse(windows,9,known,source,witnesses)
            assert data["cores"]==5268
        else:
            file=ROUND/"level-1.json.gz"
            with file.open("rb") as stream:
                checksum=sha256()
                for chunk in iter(lambda:stream.read(1<<20),b""):
                    checksum.update(chunk)
            data=analyse(joined_paths(file),9,known,{"ledger":file.name,"sha256":checksum.hexdigest()},witnesses)
            expected=json.loads((ROUND/"level-1-summary.json").read_bytes())
            assert expected["new_paths"]["188"]==data["cores"]
    return data


def main(mode):
    ledger=HERE/(mode+"-witnesses.jsonl.gz")
    partial=ledger.with_suffix(".pending")
    with partial.open("wb") as raw,gzip.GzipFile(filename="",fileobj=raw,mode="wb",mtime=0) as witnesses:
        data=run(mode,witnesses)
    partial.replace(ledger)
    data["previously_unlisted_paths"]=dict(file=ledger.name,sha256=sha256(ledger.read_bytes()).hexdigest())
    out=HERE/(mode+".json")
    tmp=out.with_suffix(".pending")
    tmp.write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    tmp.replace(out)
    print(mode,data["cores"],data["outcomes"],data["maxima_through_four_additions"],
          "fresh",data["outside_reference_shapes"],flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=["control","archive","closure","joins"])
    main(parser.parse_args().mode)
