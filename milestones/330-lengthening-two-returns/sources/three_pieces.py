"""Rebuild the far connector at site 42 and both outside tails of the four archived placements."""
from collections import Counter
from pathlib import Path
import json
from return_witness import describe


HERE = Path(__file__).resolve().parent
ALL_FAR = ((1<<256)-1)<<256
ADJ = [sum(1<<(v^(1<<j)) for j in range(9)) for v in range(512)]


def mask(path):
    return sum(1<<v for v in path)


def visit(v, allowed, path):
    yield path
    choices = ADJ[v]&allowed
    following = allowed & ~ADJ[v]
    while choices:
        bit = choices & -choices
        choices ^= bit
        w = bit.bit_length()-1
        yield from visit(w,following,path+[w])


def region(fixed, free_endpoints):
    choices = ALL_FAR & ~mask(fixed)
    for v in fixed:
        if v not in free_endpoints:
            choices &= ~ADJ[v]
    return choices


def repair(row):
    original = row["path"]
    if original[original.index(42)-1] != 34:
        original = original[::-1]
    pos = original.index(34)
    end = next(i for i in range(pos+2,len(original)) if original[i]<256)
    left = max(0, next(i for i,v in enumerate(original) if v<256)-1)
    right = min(len(original),len(original)+1-next(i for i,v in enumerate(original[::-1]) if v<256))
    pre,post = original[left:pos+1],original[end:right]
    anchors = pre[-1],post[0]
    fixed = pre+post
    choices = region(fixed,anchors)
    x,y = anchors
    # Once a prefix first reaches a neighbour of y, it must stop immediately.
    completed = []
    def bridges(v,allowed,path):
        if v!=x and ADJ[v]&(1<<y):
            completed.append(path)
            return
        candidates = ADJ[v]&allowed
        after = allowed & ~ADJ[v]
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            w = bit.bit_length()-1
            bridges(w,after,path+[w])
    bridges(x,choices,[])
    counts = Counter()
    longest = None
    for connector in completed:
        middle = pre+connector+post
        first,last = middle[0],middle[-1]
        for prefix in visit(first,region(middle,{first}),[]):
            seed = prefix[::-1]+middle
            # The original two tips anchor the opposite tails. One tail may be empty.
            for suffix in visit(last,region(seed,{last}),[]):
                size=len(seed)+len(suffix)-1
                counts[size]+=1
                if longest is None or size+1>len(longest):
                    longest=seed+suffix
    return dict(archive_index=row["archive_index"],long_representative=row["long_representative"],
                oriented_original_endpoints=[original[0],original[-1]],mutable_connector_endpoints=anchors,
                outer_tail_anchors=[pre[0],post[-1]],fixed_segments=[pre,post],connector_choices=len(completed),
                attained_length_counts=dict(sorted(counts.items())),
                longest=(describe(longest) if longest else None))


def main():
    source=json.loads((HERE/"short-return-donors.json").read_bytes())["records"]["all_99_site_matches"]
    ledger=[repair(row) for row in source]
    (HERE/"three-piece-repairs.json").write_text(json.dumps(ledger,separators=(",",":"))+"\n",encoding="ascii",newline="\n")
    for row in ledger:
        print(row["archive_index"],row["connector_choices"],sum(row["attained_length_counts"].values()),
              row["longest"] and row["longest"]["edges"])


if __name__ == "__main__":
    main()
