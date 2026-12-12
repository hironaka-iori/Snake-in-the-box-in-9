#pragma once
#include "crossings.hpp"
// Count components in Q8 by flooding the two Q7 layers simultaneously.
inline int components8(M a, M b) {
    int count = 0;
    while (a || b) {
        ++count;
        M u = a & -a, v = a ? 0 : b & -b;
        while (u || v) {
            a ^= u;
            b ^= v;
            M x = v, y = u;
            for (int j = 0; j < 7; ++j) {
                x |= q.flip(u, j);
                y |= q.flip(v, j);
            }
            u = x & a;
            v = y & b;
        }
    }
    return count;
}
// Enumerate the remaining deletions, without replacement.
struct Exact {
    long long nodes = 0, solutions = 0;
    std::function<bool(M, M)> accept;
    bool finish(Crossings &c, M b, M available, int erase, int cap) {
        ++nodes;
        int t = pop(b & c.a), e = 0;
        for (int j = 0; j < 7; ++j) {
            int d = pop(q.flip(b, j) & b) / 2;
            if (d + c.dir[j] < t)
                return false;
            e += d;
        }
        if (c.e + e + t < c.target || e > cap + 2 * erase)
            return false;
        if (!erase) {
            if (components8(c.a, b) != c.N - c.e - e - t)
                return false;
            ++solutions;
            return !accept || accept(c.a, b);
        }
        for (; pop(available) >= erase; available &= available - 1) {
            M sub = available & (available - 1);
            if (finish(c, b ^ (available & -available), sub, erase - 1, cap))
                return true;
        }
        return false;
    }
    void bind(Crossings &c, int cap) {
        c.accept = [this, &c, cap](M fixed, M d, int erase) {
            return finish(c, fixed | d, d, erase, cap);
        };
    }
};
