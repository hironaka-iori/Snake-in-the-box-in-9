"""Enumerate and independently check all 188-edge joins of the closed facet collection."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
ROUND = HERE.parent
EARLIER = ROUND.parent / "299-generated-facets" / "audit"
sys.path.insert(0, str(EARLIER))
spec = spec_from_file_location("closed_facets299", EARLIER / "closure.py")
closure = module_from_spec(spec)
spec.loader.exec_module(closure)
census = closure.census
read, save = closure.read, closure.save


def filehash(path):
    with path.open("rb") as f:
        from hashlib import file_digest
        return file_digest(f, "sha256").hexdigest()


def write_line(stream, row):
    stream.write((json.dumps(row, separators=(",",":"))+"\n").encode("ascii"))


def seal(path, rows):
    temporary = path.with_suffix(".tmp")
    with temporary.open("wb") as raw, gzip.GzipFile(filename="",fileobj=raw,mode="wb",mtime=0,compresslevel=5) as output:
        for row in rows:
            write_line(output,row)
    temporary.replace(path)


def compile_worker(scratch, points):
    inp, expr = scratch/"input", scratch/"join.exe"
    with inp.open("w",encoding="ascii") as out:
        for p in points:
            print(",".join(map(str,p)),file=out)
    compiler = Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")
    subprocess.run([compiler,"/nologo","/optimize+",f"/out:{expr}",census.NATIVE],check=True)
    return inp,expr


def audit_range(points, hashes, inp, expr, first, last, scratch):
    base = f"range-{first:05}-{last:05}"
    ledger, payload = HERE/(base+".json"), HERE/(base+".jsonl.gz")
    if ledger.exists():
        data = read(ledger)
        assert data["inputs"] == hashes and data["payload_sha256"] == filehash(payload)
        assert [data["summary"][k] for k in ("first","last_exclusive","forests","threshold")] == [first,last,len(points),188]
        return
    raw = scratch/"result"
    subprocess.run([expr,inp,"188",raw,str(first),str(last-first),"census"],check=True)
    keys, counts, terminal = set(), Counter(), {}

    def verified_rows():
        with raw.open("rb") as source:
            for line in source:
                row = json.loads(line)
                if "first" in row:
                    assert [row[k] for k in ("first","last_exclusive","forests","threshold")] == [first,last,len(points),188]
                    assert not terminal
                    terminal.update(row)
                    continue
                assert not terminal
                census.verify(row,points,188)
                length = len(row["path"])-1
                assert row["normal_word"] not in keys
                keys.add(row["normal_word"])
                counts[length] += row["count"]
                yield row
        assert sum(counts.values()) == terminal["solutions"]
    seal(payload,verified_rows())
    save(ledger,dict(inputs=hashes,summary=terminal,by_length=dict(counts),
                     distinct_shapes=len(keys),payload_sha256=filehash(payload)))
    print(first,last,dict(sorted(counts.items())),len(keys),"shapes",flush=True)


def merge(points,hashes):
    ledgers = sorted(HERE.glob("range-*.json"))
    cursor = 0
    totals = Counter()
    full = {}
    ledger_hashes = {}
    with TemporaryDirectory() as tmp:
        connection = sqlite3.connect(str(Path(tmp)/"shapes.sqlite"))
        connection.execute("CREATE TABLE shapes (word TEXT PRIMARY KEY, multiplicity INTEGER, first_record BLOB)")
        for p in ledgers:
            item = read(p); summary = item["summary"]
            assert item["inputs"] == hashes and summary["threshold"] == 188 and summary["forests"] == len(points)
            assert summary["first"] == cursor < summary["last_exclusive"]
            cursor = summary["last_exclusive"]
            for k in ("h0","h1"):
                assert full.setdefault(k,summary[k]) == summary[k]
            totals.update({k:summary[k] for k in census.ADDITIVE})
            payload = p.with_suffix(".jsonl.gz")
            assert filehash(payload) == item["payload_sha256"]
            ledger_hashes[p.name] = filehash(p)
            local_sum = local_count = 0
            with gzip.open(payload,"rb") as records:
                for raw in records:
                    r = json.loads(raw)
                    local_sum += r["count"]; local_count += 1
                    connection.execute("INSERT INTO shapes VALUES (?, ?, ?) ON CONFLICT(word) DO UPDATE "
                                       "SET multiplicity=multiplicity+excluded.multiplicity",
                                       (r["normal_word"],r["count"],raw))
            assert local_sum == summary["solutions"] and local_count == item["distinct_shapes"]
            connection.commit()
        assert cursor == len(points),("incomplete coverage",cursor)
        baseline_file = EARLIER/"closure-census-7.json"
        baseline = read(baseline_file)
        assert baseline["sha256"]["facets"] == hashes["facets"]
        remaining = {r["normal_word"]:r["count"] for r in baseline["witnesses"]}
        placements, classes = Counter(), Counter()

        def exact_parents():
            for word, multiplicity, raw in connection.execute("SELECT word,multiplicity,first_record FROM shapes ORDER BY word"):
                length = len(word)
                classes[length] += 1
                placements[length] += multiplicity
                if length >= 189:
                    assert remaining.pop(word) == multiplicity
                    continue
                assert length == 188
                row = json.loads(raw); row["count"] = multiplicity
                yield row
        out = HERE/"exact-188.jsonl.gz"
        seal(out,exact_parents())
        assert not remaining and sum(placements.values()) == totals["solutions"]
        connection.close()
    result = dict(inputs=hashes,complete_range=[0,cursor],summary=dict(full,**totals),
                  crossing_placements=dict(placements),distinct_shapes=dict(classes),
                  previous_census_sha256=filehash(baseline_file),shard_ledgers_sha256=ledger_hashes,
                  parents_sha256=filehash(out))
    save(HERE/"parents-188.json",result)
    print("Complete:",dict(sorted(placements.items())),"placements,",dict(sorted(classes.items())),"shapes.",flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--stop",type=int)
    ap.add_argument("--batch",type=int,default=3500)
    ap.add_argument("--seconds",type=int,default=650)
    ap.add_argument("--merge",action="store_true")
    args = ap.parse_args()
    points,level,_ = closure.snapshot(7)
    assert level == 7 and len(points) == 22526
    hashes = dict(facets=closure.fingerprint(points),native=filehash(census.NATIVE))
    if args.merge:
        merge(points,hashes)
        return
    end = len(points) if args.stop is None else args.stop
    assert 0 <= args.start < end <= len(points) and args.batch>0 and args.seconds>0
    started = monotonic()
    with TemporaryDirectory() as temp:
        scratch = Path(temp)
        inp,expr = compile_worker(scratch,points)
        for first in range(args.start,end,args.batch):
            if monotonic()-started >= args.seconds:
                print("Stopped before source",first,"after sealing every completed range.",flush=True)
                return
            audit_range(points,hashes,inp,expr,first,min(end,first+args.batch),scratch)
    if args.start == 0 and end == len(points):
        merge(points,hashes)


if __name__ == "__main__":
    main()
