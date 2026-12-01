"""Recombine two compatible archived paths at one common vertex."""
from pathlib import Path
from collections import Counter, defaultdict
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "292-rebuilding-a-free-block"))
import closure

LOW = [sum(1 << v for v in range(512) if not v & (1 << i)) for i in range(9)]


def closed_neighbourhood(mask):
    result = mask
    for i, low in enumerate(LOW):
        step = 1 << i
        result |= ((mask & low) << step) | ((mask & ~low) >> step)
    return result


def masks_at_junctions(paths, start, stop):
    # Work with a few junctions at once so the stored halves do not grow
    # proportionally to the number of vertices in the whole cube.
    halves = defaultdict(set)
    for path in paths:
        for orientation in (path, reversed(path)):
            prefix = 0
            for v in orientation:
                if start <= v < stop and prefix:
                    halves[v].add(prefix)
                prefix |= 1 << v
    return halves


def classify(job):
    pins = {job["path"][i] for a,b in job["blocks"] for i in range(a,b+1)}
    required = sum(1 << v for v in pins)
    images = closure.compatible(job)
    records = {tag:p for tag,p,word in closure.records(9)[0]}
    paths = []
    for vertices,(tag,perm,translation) in images.items():
        p = records[tag]
        path = closure.affine(p, closure.edges(p), perm, translation)
        assert set(path) == vertices and pins <= vertices
        paths.append(path)
    counts = Counter()
    result = dict(start=job["start"], blocks=job["blocks"], compatible_images=len(paths),
                  compatible_shapes=len({m[0] for m in images.values()}), counts=counts)
    for start in range(0,512,32):
        for v,halves in masks_at_junctions(paths,start,start+32).items():
            joint = 1 << v
            pieces = sorted(((h.bit_count(),h) for h in halves),reverse=True)
            counts["junctions"] += 1
            counts["distinct_nonempty_halves"] += len(pieces)
            for i,(length,left) in enumerate(pieces):
                if 2*length < 192:
                    break
                forbidden = closed_neighbourhood(left)
                missing = required & ~(joint | left)
                for j in range(i+1,len(pieces)):
                    other,right = pieces[j]
                    if length+other < 192:
                        break
                    counts["length_eligible_pairs"] += 1
                    if missing & ~right:
                        continue
                    counts["length_and_pin_eligible_pairs"] += 1
                    if forbidden & right:
                        continue
                    selected = joint | left | right
                    witness = closure.cube.order([u for u in range(512) if selected & (1<<u)])
                    assert len(witness)-1 == length+other and pins <= set(witness)
                    return dict(result,status="witness",junction=v,path=witness)
    return dict(result,status="exhausted")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("starts",nargs="*",type=int)
    args = parser.parse_args()
    path = closure.donors()["changed-9"][1]
    ledger = HERE / "splices.jsonl"
    done = {r["start"] for r in map(json.loads,ledger.read_bytes().splitlines())} if ledger.exists() else set()
    for job in closure.cases("changed-9",9,path,16,80,12):
        if job["start"] in done or (args.starts and job["start"] not in args.starts):
            continue
        row = classify(job)
        with ledger.open("a",encoding="utf8") as f:
            f.write(json.dumps(row,separators=(",",":"))+"\n")
        print(job["start"],row["compatible_images"],row["status"],flush=True)
        if row["status"] == "witness":
            break


if __name__ == "__main__":
    main()
