"""For each bank 191, longest interval [a,b] of p such that t_{p+m} = pi(t_p) for one injective
partial map pi, over all shifts m. Reports the best (coverage = b-a+1+m positions) per snake."""
import json, collections
bank = json.load(open("../../../work/bank9.json"))
res = []
for e in bank:
    s = e["vertex_sequence"]; t = [(s[i]^s[i+1]).bit_length()-1 for i in range(len(s)-1)]
    L = len(t); best = (0, 0, None)
    for m in range(1, L):
        pairs = [(t[p], t[p+m]) for p in range(L-m)]
        a = 0; f = collections.Counter(); fwd = {}; bwd = {}
        # two-pointer over p with multiset of pairs
        cnt = collections.Counter()
        for b in range(len(pairs)):
            x, y = pairs[b]; cnt[(x, y)] += 1
            def bad():
                fx = collections.defaultdict(set); by = collections.defaultdict(set)
                for (u, v), c in cnt.items():
                    if c: fx[u].add(v); by[v].add(u)
                return any(len(z) > 1 for z in fx.values()) or any(len(z) > 1 for z in by.values())
            while bad():
                cnt[pairs[a]] -= 1; a += 1
            span = b - a + 1
            if span > best[0]:
                mp = {u: v for (u, v), c in cnt.items() if c}
                if all(mp.get(v, u) == u for u, v in mp.items()): continue
                best = (span, m, mp)
    span, m, mp = best
    # order of the partial permutation (on its domain if closed)
    res.append((span + m, span, m, mp))
res.sort(key=lambda r:(r[0],r[1]), reverse=True)
for r in res[:8]: print("cover", r[0], "span", r[1], "m", r[2], "pi", r[3])
print("median cover", sorted(r[0] for r in res)[len(res)//2])
