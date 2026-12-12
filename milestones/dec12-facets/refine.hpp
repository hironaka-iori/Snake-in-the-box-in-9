#pragma once
#include "forest.hpp"
struct Refined : Test {
    long long end = 0;
    bool refine(M d, M occupied = 0) {
        if (++nodes > end)
            return true;
        int top = hi;
        if (occupied) {
            M one = 0, two = 0;
            for (int j = 0; j < 7; ++j) {
                M adj = q.flip(occupied, j) & occupied;
                if (two & adj)
                    return false;
                two |= one & adj;
                one |= adj;
            }
            if (two)
                for (int j = 0; j < 7; ++j)
                    d &= ~(q.flip(two, j) & ~occupied);
        }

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

        if (pop(d) < N - n - top)
            return false;
        // Delete high-degree vertices temporarily to obtain a cover F of
        // maximum degree two. Each deletion costs at most two true edges.
        int x = -1;
        M f = d;
        int holes = 0;
        while (true) {
            M one = 0, two = 0, three = 0, four = 0;
            for (int j = 0; j < 7; ++j) {
                M adj = q.flip(f, j) & f;
                four |= three & adj;
                three |= two & adj;
                two |= one & adj;
                one |= adj;
            }
            if (!three)
                break;
            int v = first(four ? four : three);
            if (four) {
                int best = 4;
                for (M z = four; z; z &= z - 1) {
                    int w = first(z);
                    int deg = pop(q.near[w] & f);
                    if (deg > best)
                        best = deg, v = w;
                }
            }
            if (x < 0)
                x = v;
            f ^= bit(v);
            ++holes;
        }
        int r[7];
        for (int j = 0; j < 7; ++j)
            r[j] = e[j] + pop(q.flip(f, j) & f) / 2;
        std::sort(r, r + 7);
        r[0] += 2 * holes;
        for (int j = 1; j < 7; ++j) {
            r[j] += r[j - 1];
            top = std::min(top, r[j] / j);
        }
        if (top < lo || r[6] + 2 * top < N - C)
            return false;
        int need = N - n - top - holes, parts = C - c + top + holes;
        M todo = f;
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
        // At maximum degree two, test whether enough crossings have a possible
        // horizontal neighbour without removing too many edges.
        if (x < 0)
            return leaf(d);
        if (!(occupied & bit(x)) && refine(d ^ bit(x), occupied))
            return true;
        M around = q.near[x] & d, base = d ^ around;
        for (M u = around; u; u &= u - 1)
            for (M v = u & (u - 1); v; v &= v - 1) {
                M keep = (u & -u) | (v & -v);
                if (occupied & around & ~keep)
                    continue;
                // Pad a short true neighbour set with the largest unused
                // indices. Entries that cannot be padding are compulsory.
                M fixed = occupied | bit(x);
                if (v & (v - 1))
                    fixed |= keep;
                else if (pop(u) > 2)
                    fixed |= u & -u;
                if (refine(base | keep, fixed))
                    return true;
            }
        return false;
    }

    bool possible(M w, int cap, bool bound_cut = false) {
        if (!admissible(w, cap))
            return false;
        if (bound_cut)
            hi = std::min(hi, (n - c + cap) / 7);
        if (hi < lo)
            return false;
        end = nodes + 450000;
        return refine(~a);
    }
};
