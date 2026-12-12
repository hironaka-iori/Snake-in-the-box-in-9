#pragma once
#include "rich.hpp"
namespace rich {
// Translate an isolated vertex, or a leaf if there are no isolates,
// to zero. Try every tied ordering by the rooted facet populations.
M canon(M v) {
    M firstrow = 0, interior = 0;
    for (int i = 0; i < 7; ++i) {
        M next = q.flip(v, i) & v;
        interior |= firstrow & next;
        firstrow |= next;
    }
    M origins = v & ~firstrow;
    if (!origins)
        origins = firstrow & ~interior;
    if (!origins)
        throw runtime_error("empty forest or cycle");
    M result = ~M(0);
    for (; origins; origins &= origins - 1) {
        M w = v;
        int x = first(origins);
        for (int i = 0; i < 7; ++i)
            if (x >> i & 1)
                w = q.flip(w, i);
        array<U, 7> sig{};
        array<int, 7> order = {0, 1, 2, 3, 4, 5, 6};
        for (int i = 0; i < 7; ++i) {
            M part = w & q.low[i];
            int counts[7];
            for (int j = 0; j < 7; ++j)
                counts[j] = pop(part & q.low[j]);
            sort(counts, counts + 7);
            U key = pop(part);
            for (int z : counts)
                key = key * 128 + z;
            sig[i] = key;
        }
        sort(order.begin(), order.end(),
             [&](int i, int j) { return sig[i] < sig[j] || (sig[i] == sig[j] && i < j); });
        for (;;) {
            auto p = order;
            M u = w;
            // Move axis p[i] into slot i by swapping bit positions.
            for (int i = 0; i < 7; ++i)
                if (p[i] != i) {
                    int j = p[i], s = (1 << j) - (1 << i);
                    M a = q.low[i] & ~q.low[j], b = q.low[j] & ~q.low[i];
                    u = (u & ~(a | b)) | ((u & b) << s) | ((u & a) >> s);
                    int k = i + 1;
                    while (p[k] != i)
                        ++k;
                    p[k] = j;
                    p[i] = i;
                }
            result = min(result, u);
            int l = 0, r;
            for (; l < 7; l = r) {
                for (r = l + 1; r < 7 && sig[order[l]] == sig[order[r]]; ++r) {
                }
                if (next_permutation(order.begin() + l, order.begin() + r))
                    break;
            }
            if (l == 7)
                break;
        }
    }
    return result;
}
template <class Callback>
void orbits(const vector<Face> &six, int n, int threshold, Callback visit,
            long long *raw = nullptr) {
    set<M> seen;
    for (auto a : six) {
        bool prepared = false;
        rich::enumerate(a, n, threshold, [&](M w, int e) {
            if (raw)
                ++*raw;
            if (!prepared) {
                stabilize(a.mask);
                prepared = true;
            }
            if (!representative(U(w >> 64)))
                return;
            M key = canon(w);
            if (seen.insert(key).second)
                visit(key, e);
        });
    }
}
} // namespace rich
