"""Close the stated seeds under recolourings and one-vertex endpoint moves."""
from collections import Counter, defaultdict, deque
from datetime import datetime
from itertools import combinations
from pathlib import Path
import gzip
import json
import sys
from time import time

from recolour import HERE, check_path, free_components, key, source

M = HERE.parents[1]


def vertices(word):
    path = [0]
    for axis in word:
        path.append(path[-1] ^ (1 << axis))
    return path


def seed_bank(bank):
    if bank == "eight96":
        dim, _, paths = source(bank, 0, 11)
        return dim, [key(p) for p in paths]
    if bank != "all189":
        raise ValueError(bank)
    dim, _, paths = source("pool189", 0, 3754)
    previous = M / "321-rejoining-a-severed-arm/extended-187-850000-harvest-outside189.txt.gz"
    with gzip.open(previous, "rb") as stream:
        more = [bytes(axis - 97 for axis in line.strip()) for line in stream]
    return dim, [key(p) for p in paths] + more


def search(bank, cap, deadline=None):
    dim, seeds = seed_bank(bank)
    floor = len(seeds[0])
    finish = 98 if dim == 8 else 192
    words = seeds[:]
    index = {word: i for i, word in enumerate(seeds)}
    if len(index) != len(seeds):
        raise ValueError("Repeated seed shape")
    groups = list(range(len(words)))
    forest = defaultdict(list)
    discovered = Counter()
    cursor = 0
    longer = None
    capped = False
    time_limited = False

    def group(i):
        while groups[i] != i:
            groups[i] = groups[groups[i]]
            i = groups[i]
        return i

    def consider(p, move):
        nonlocal capped, longer
        word = key(p)
        if dim == 9 and len(word) == 192:
            check_path(p, dim)
            longer = dict(vertices=p, from_word=words[cursor].hex(), move=move)
        child = index.get(word)
        if child is None:
            if len(index) >= cap:
                capped = True
                return
            check_path(p, dim)
            child = len(words)
            index[word] = child
            words.append(word)
            groups.append(child)
            discovered[move[0]] += 1
        left, right = group(cursor), group(child)
        if left != right:
            groups[right] = left
            forest[cursor].append(child)
            forest[child].append(cursor)

    while cursor < len(words) and not capped and longer is None:
        if deadline is not None and time() >= deadline:
            time_limited = True
            break
        q = vertices(words[cursor])
        contacts = [[] for _ in range(1 << dim)]
        for i, v in enumerate(q):
            contacts[v].append(i)
            for axis in range(dim):
                contacts[v ^ (1 << axis)].append(i)
        if len(q)-1 > floor:
            consider(q[1:], ["delete", "first"])
            consider(q[:-1], ["delete", "last"])
        if len(q)-1 < finish:
            for end in (0, -1):
                for axis in range(dim):
                    v = q[end] ^ (1 << axis)
                    if len(contacts[v]) == 1:
                        p = [v]+q if end == 0 else q+[v]
                        consider(p, ["extend", "first" if end == 0 else "last", axis])
        for a, b in combinations(range(dim), 2):
            mask = (1 << a) | (1 << b)
            _, free = free_components(q, mask, contacts)
            for choice in range(1, 1 << len(free)):
                p = q[:]
                for k, positions in enumerate(free):
                    if choice & (1 << k):
                        for i in positions:
                            p[i] ^= mask
                consider(p, ["recolour", a, b, choice])
        cursor += 1
        if cursor % 1000 == 0:
            print("visited", cursor, "reached", len(words), flush=True)

    by_group = defaultdict(list)
    for i in range(len(words)):
        by_group[group(i)].append(i)
    bounds = [max(len(words[i]) for i in by_group[group(j)]) for j in range(len(seeds))] if dim == 8 else []
    chains = []
    if dim == 8:
        # Reverse a breadth-first traversal from all attained 98-edge targets.
        previous = {i: None for i, w in enumerate(words) if len(w) == finish}
        queue = deque(previous)
        while queue:
            i = queue.popleft()
            for j in forest[i]:
                if j not in previous:
                    previous[j] = i
                    queue.append(j)
        for j in range(len(seeds)):
            if j in previous:
                chain = []
                i = j
                while i is not None:
                    chain.append(words[i].hex())
                    i = previous[i]
                chains.append(dict(seed=j, words=chain))
    outside_long = {}
    if dim == 9:
        for length, label, size in [(190, "near190", 1042), (191, "records", 131)]:
            reference = {key(p) for p in source(label, 0, size)[2]}
            outside_long[length] = [w.hex() for w in words if len(w) == length and w not in reference]
    newly_reached = sorted(w for w in words[len(seeds):] if len(w) == floor)
    binary = b"".join(w.hex().encode() + b"\n" for w in newly_reached)
    stem = bank + "-regrow"
    (HERE / (stem + "-new-words.txt.gz")).write_bytes(gzip.compress(binary, mtime=0))
    visited = cursor - int(capped)
    if time_limited or capped:
        frontier = b"".join(w.hex().encode() + b"\n" for w in words[visited:])
        (HERE / (stem + "-frontier.txt.gz")).write_bytes(gzip.compress(frontier, mtime=0))
    result = dict(bank=bank, floor=floor, dimension=dim, seeds=len(seeds), cap=cap,
                  visited=visited, reached=len(words), capped=capped, time_limited=time_limited,
                  longer_witness=longer, unvisited_shapes=len(words)-visited,
                  counts=dict(sorted(Counter(map(len, words)).items())), components=len(by_group),
                  component_sizes=dict(sorted(Counter(map(len, by_group.values())).items())),
                  first_discovery_by_move=dict(discovered), new_at_floor=len(newly_reached),
                  outside_high_archive=outside_long, seed_maxima=bounds, eight_target_chains=chains)
    (HERE / (stem+".json")).write_text(
        json.dumps(result, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")
    print({k:result[k] for k in ("seeds","visited","reached","capped","counts","new_at_floor","seed_maxima")})
    print("outside", {k:len(v) for k,v in outside_long.items()}, "longer", longer is not None)


if __name__ == "__main__":
    deadline = datetime.fromisoformat(sys.argv[3]).timestamp() if len(sys.argv) > 3 else None
    search(sys.argv[1], int(sys.argv[2]), deadline)
