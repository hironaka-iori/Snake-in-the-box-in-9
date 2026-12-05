"""Recover an explicit move from a Round 321 seed to the additional 189-edge shape."""
from itertools import combinations
import gzip
import json
from regrow_recolour import HERE, check_path, free_components, key, seed_bank, vertices


def main():
    dim, seeds = seed_bank("all189")
    seed_ids = {word:i for i,word in enumerate(seeds)}
    extra, = gzip.decompress((HERE / "all189-regrow-new-words.txt.gz").read_bytes()).split()
    q = vertices(bytes.fromhex(extra.decode()))
    check_path(q, dim)
    contacts = [[] for _ in range(1 << dim)]
    for i, v in enumerate(q):
        contacts[v].append(i)
        for axis in range(dim):
            contacts[v ^ (1 << axis)].append(i)
    moves = []
    for a,b in combinations(range(dim),2):
        mask = (1 << a) | (1 << b)
        _, free = free_components(q, mask, contacts)
        for choice in range(1,1 << len(free)):
            p = q[:]
            changed = []
            for j, positions in enumerate(free):
                if choice & (1 << j):
                    changed.extend(positions)
                    for i in positions:
                        p[i] ^= mask
            parent = seed_ids.get(key(p))
            if parent is not None:
                check_path(p,dim)
                moves.append(dict(seed=parent,axes=[a,b],positions=sorted(changed),
                                  predecessor_vertices=p))
    if not moves:
        raise ValueError("No direct starting donor identified")
    (HERE / "additional-189.json").write_text(
        json.dumps(dict(edges=189,vertices=q,moves_from_seeds=moves),
                   separators=(",", ":"))+"\n",encoding="utf8",newline="\n")
    print("Exact seed predecessors",len(moves),[(r["seed"],r["axes"]) for r in moves])


if __name__=="__main__":
    main()
