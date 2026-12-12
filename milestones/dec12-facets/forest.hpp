#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <vector>

using U = std::uint64_t;
using M = unsigned __int128;
constexpr M bit(int x) { return M(1) << x; }
int pop(M s) { return std::popcount(U(s)) + std::popcount(U(s >> 64)); }
int first(M s) { return U(s) ? std::countr_zero(U(s)) : 64 + std::countr_zero(U(s >> 64)); }
bool representative(U x);
struct Cube {
    M low[7]{}, near[128]{}, even = 0;
    Cube() {
        for (int x = 0; x < 128; ++x) {
            if (!(std::popcount(unsigned(x)) & 1))
                even |= bit(x);
            for (int i = 0; i < 7; ++i) {
                if (!(x >> i & 1))
                    low[i] |= bit(x);
                near[x] |= bit(x ^ (1 << i));
            }
        }
    }
    M flip(M s, int j) const { return ((s & low[j]) << (1 << j)) | ((s & ~low[j]) >> (1 << j)); }
} q;
// S contains D, the part of B at addresses outside A.
// Root candidates are equivalent under symmetries fixing the first Q6 section.
struct Test {
    int N = 115, C = 13;
    M a;
    int n, c, lo, hi;
    long long nodes = 0;
    std::array<int, 7> e;

    // Each crossing has room for at most one horizontal edge in B.
    // Count candidate crossings once overall and once per possible direction.
    bool leaf(M d) {
        int count[7], edges = 0;
        M eligible = a, one = 0;
        for (int j = 0; j < 7; ++j) {
            edges += (count[j] = e[j] + pop(q.flip(d, j) & d) / 2);
            M adj = q.flip(a, j);
            eligible &= ~(one & adj);
            one |= adj;
        }
        for (int t = lo; t <= hi; ++t) {
            int target = std::max(N - C, 8 * t);
            int loss = edges + 2 * t - target, drop = pop(d) + t + n - N;
            if (loss < 0 || drop < 0)
                continue;
            int need[7], miss = 0;
            for (int j = 0; j < 7; ++j)
                miss += (need[j] = std::max(0, t - count[j]));
            if (miss > t)
                continue;
            int demand = std::max(miss, t - loss);
            int directions[7] = {}, possible = 0;
            for (M z = eligible; z; z &= z - 1) {
                int x = first(z);
                M nn = d & q.near[x];
                if (!nn || pop(nn) > drop + 1)
                    continue;
                bool ok = false;
                for (M y = nn; y; y &= y - 1) {
                    int v = first(y), j = std::countr_zero(unsigned(x ^ v));
                    if (!need[j] && t == miss)
                        continue;
                    // x crosses and uses the edge to v. Other neighbours of x
                    // must disappear. They are independent, so no edge is counted twice.
                    M erased = nn ^ bit(v);
                    int spare = loss, extra = 0;
                    for (int k = 0; k < 7; ++k) {
                        int delta = pop(q.flip(erased, k) & d);
                        spare -= delta;
                        extra += std::max(0, t - count[k] + delta) - need[k];
                    }
                    if (spare < 0 || extra + miss > t)
                        continue;
                    if (pop(q.near[v] & d) > 1 && (spare == 0 || drop == pop(erased)))
                        continue;
                    ++directions[j];
                    ok = true;
                }
                possible += ok;
            }
            if (possible < demand)
                continue;
            bool ok = true;
            for (int j = 0; j < 7; ++j)
                if (need[j] > directions[j])
                    ok = false;
            if (ok)
                return true;
        }
        return false;
    }
    bool search(M d) {
        ++nodes;
        int top = hi;
        if (d != ~a) {
            // Every r directions retain at least (r-1)t edges in A and D.
            int b[7];
            for (int j = 0; j < 7; ++j)
                b[j] = e[j] + pop(q.flip(d, j) & d) / 2;
            std::sort(b, b + 7);
            for (int i = 1; i < 7; ++i) {
                b[i] += b[i - 1];
                top = std::min(top, b[i] / i);
            }
            if (top < lo || b[6] + 2 * top < N - C)
                return false;
        }
        int need = N - n - top, parts = C - c + top;
        if (pop(d) < need)
            return false;
        // A subset with <=parts components is covered by that many components of d.
        M todo = d;
        int sizes[128], k = 0;
        while (todo) {
            M layer = todo & -todo;
            todo ^= layer;
            int size = 0;
            while (layer) {
                size += pop(layer);
                M next = 0;
                for (int j = 0; j < 7; ++j)
                    next |= q.flip(layer, j);
                layer = next & todo;
                todo ^= layer;
            }
            sizes[k++] = size;
        }
        if (k > parts) {
            std::sort(sizes, sizes + k, std::greater<int>());
            if (std::accumulate(sizes, sizes + parts, 0) < need)
                return false;
        }
        int x = -1, best = 2;
        for (M z = d; z; z &= z - 1) {
            int v = first(z), deg = pop(d & q.near[v]);
            if (deg > best)
                best = deg, x = v;
        }
        // At maximum degree two, test whether enough crossings have a possible
        // horizontal neighbour without removing too many edges.
        if (x < 0)
            return leaf(d);
        if (search(d ^ bit(x)))
            return true;
        M around = q.near[x] & d, base = d ^ around;
        for (M u = around; u; u &= u - 1)
            for (M v = u & (u - 1); v; v &= v - 1)
                if (search(base | (u & -u) | (v & -v)))
                    return true;
        return false;
    }
    bool admissible(M fixed, int partner_cap) {
        a = fixed;
        n = pop(a);
        std::array<int, 7> order{0, 1, 2, 3, 4, 5, 6};
        int edges = 0;
        for (int j = 0; j < 7; ++j)
            edges += (e[j] = pop(q.flip(a, j) & a) / 2);
        c = n - edges;
        if (n * 2 == N)
            partner_cap = std::min(partner_cap, edges);
        lo = std::max({0, c + 1 - C, N - C - edges - partner_cap});
        hi = (N - 1) / 8;
        if (lo > hi || edges + partner_cap < N - C - (N - C) / 8)
            return false;
        std::sort(order.begin(), order.end(), [&](int i, int j) { return e[i] < e[j]; });
        // At the root cap prefix-edge incidences at two on either parity.
        M d = ~a, one = 0, two = 0;
        int k = 0;
        for (int i = 0; i < 7; ++i) {
            int j = order[i];
            M f = q.flip(d, j) & d;
            two |= one & f;
            one |= f;
            k += e[j];
            int cap = std::min(pop(one & q.even) + pop(two & q.even),
                               pop(one & ~q.even) + pop(two & ~q.even));
            if (i)
                hi = std::min(hi, (k + cap) / i);
            if (hi < lo)
                return false;
        }
        return representative(U(a >> 64));
    }
    bool test(M fixed, int partner_cap = 100) {
        return admissible(fixed, partner_cap) && search(~a);
    }
};
