#!/usr/bin/env python3
"""Split one snake prefix in Q_n into all its extensions by k more edges.

Usage: split_prefix.py N K < prefix_line > children
Reads one vertex list (a snake prefix) from stdin and prints, one per line, every extension of it
by K edges. These are exactly the extensions that the exact DFS in beam.c would branch over:
  - the new head w must be off the path and adjacent to the old head only (snake rule);
  - symmetry break: a coordinate never used so far may be used only if it is the lowest unused one
    (beam.c: d < nused + 1, nused = 1 + highest coordinate used by the prefix).
Extensions with the same vertex set, head and number of used coordinates have the same completions,
so only one of them is kept.
The union of the children's exact completions is the prefix's exact completion set, so
max over children = max of the prefix and "no child reaches 192" = "the prefix does not reach 192".
"""
import sys


def main():
    n, k = int(sys.argv[1]), int(sys.argv[2])
    p = [int(x) for x in sys.stdin.read().split()]
    nused = 1 + max((p[i] ^ p[i + 1]).bit_length() - 1 for i in range(len(p) - 1))
    nb = {}
    for v in p:
        for d in range(n):
            u = v ^ (1 << d)
            nb[u] = nb.get(u, 0) + 1
    onp = set(p)
    seen = set()
    out = []

    def rec(path, nused, depth):
        if depth == k:
            key = (frozenset(path[len(p):]), path[-1], nused)
            if key not in seen:
                seen.add(key)
                out.append(path[:])
            return
        h = path[-1]
        lim = nused + 1 if nused < n else n
        for d in range(lim):
            w = h ^ (1 << d)
            if w in onp or nb.get(w, 0) != 1:
                continue
            onp.add(w)
            for e in range(n):
                u = w ^ (1 << e)
                nb[u] = nb.get(u, 0) + 1
            path.append(w)
            rec(path, nused + 1 if d == nused else nused, depth + 1)
            path.pop()
            for e in range(n):
                nb[w ^ (1 << e)] -= 1
            onp.discard(w)

    rec(list(p), nused, 0)
    for c in out:
        print(" ".join(map(str, c)))
    print(f"split: prefix {len(p) - 1} edges -> {len(out)} children of {len(p) - 1 + k} edges", file=sys.stderr)


if __name__ == "__main__":
    main()
