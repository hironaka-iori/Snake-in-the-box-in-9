"""Join separately aligned archive prefixes across one cube edge."""
from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path
import argparse
import json
from splice import closure

HERE = Path(__file__).resolve().parent
NEIGHBOURS = [sum(1 << (v ^ (1 << axis)) for axis in range(9)) for v in range(512)]


def aligned_images(run):
    """Stream distinct images carrying a contiguous segment onto the specified run."""
    bank = closure.records(9)[0]
    table = closure.index(9,len(run)-1)
    images = set()
    for target in (run,run[::-1]):
        pattern,axes = closure.signature(closure.edges(target))
        for n,i,old_axes in table.get(pattern,()):
            name,path,word = bank[n]
            missing = sorted(set(range(9))-set(old_axes))
            for completion in permutations(sorted(set(range(9))-set(axes))):
                axis_map = dict(zip(old_axes,axes))
                axis_map.update(zip(missing,completion))
                perm = tuple(axis_map[j] for j in range(9))
                translation = target[0] ^ sum(1 << perm[j] for j in range(9) if path[i] & (1<<j))
                image = closure.affine(path,word,perm,translation)
                assert image[i:i+len(run)] == target
                mask = sum(1 << v for v in image)
                if mask not in images:
                    images.add(mask)
                    yield image, (name,perm,translation)


def catalogue(run,other):
    required = sum(1<<v for v in run)
    other_required = sum(1<<v for v in other)
    halves = defaultdict(dict)
    count = 0
    for image,mapping in aligned_images(run):
        count += 1
        for reverse in (False,True):
            mask = hood = 0
            for tip in (reversed(image) if reverse else image):
                bit = 1<<tip
                # A vertex before the tip may have no contact with the other run.
                if bit & other_required or hood & other_required:
                    break
                mask |= bit
                hood |= NEIGHBOURS[tip] | bit
                if (hood & other_required).bit_count() > 1:
                    break
                if mask & required == required:
                    halves[tip].setdefault(mask,(hood,mapping,reverse))
    closure.index.cache_clear()
    return halves,count


def decide(job):
    a,b = [job["path"][lo:hi+1] for lo,hi in job["blocks"]]
    left,lc = catalogue(a,b)
    right,rc = catalogue(b,a)
    lengths = {v:sorted(((mask.bit_count(),mask) for mask in by_mask),reverse=True)
               for v,by_mask in right.items()}
    counts = Counter()
    result = dict(start=job["start"],blocks=job["blocks"],images=[lc,rc],
                  eligible_prefixes=[sum(map(len,left.values())),sum(map(len,right.values()))],counts=counts)
    for u,by_mask in left.items():
        for axis in range(9):
            v = u ^ (1<<axis)
            if v not in right:
                continue
            for l,(hood,lmap,lrev) in by_mask.items():
                n = l.bit_count()
                if NEIGHBOURS[v] & l != 1<<u:
                    continue
                for m,r in lengths[v]:
                    if n+m < 193:
                        break
                    counts["pairs_after_length_and_right_tip_filter"] += 1
                    if hood & r != 1<<v:
                        continue
                    selected = l | r
                    path = closure.cube.order([w for w in range(512) if selected & (1<<w)])
                    assert len(path)==n+m and set(a+b)<=set(path)
                    _,rmap,rrev=right[v][r]
                    return dict(result,status="witness",joining_edge=[u,v],path=path,
                                parents=[dict(mapping=lmap,reversed=lrev,vertices=n),
                                         dict(mapping=rmap,reversed=rrev,vertices=m)])
    return dict(result,status="exhausted")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("starts",nargs="*",type=int)
    args=parser.parse_args()
    selected=set(args.starts or [40,52,64,76])
    assert selected <= {40,52,64,76}
    path=closure.donors()["changed-9"][1]
    ledger=HERE/"separate-runs.jsonl"
    done={r["start"] for r in map(json.loads,ledger.read_bytes().splitlines())} if ledger.exists() else set()
    for job in closure.cases("changed-9",9,path,16,80,12):
        if job["start"] not in selected-done:
            continue
        result=decide(job)
        with ledger.open("a",encoding="utf8") as f:
            f.write(json.dumps(result,separators=(",",":"))+"\n")
        print(result["start"],result["images"],result["eligible_prefixes"],result["status"],flush=True)
        if result["status"]=="witness":
            break


if __name__=="__main__":
    main()
