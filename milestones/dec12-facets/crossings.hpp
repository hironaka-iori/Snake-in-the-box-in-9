#pragma once
#include "forest.hpp"
struct Crossings {
    int target, N, other;
    M a;
    int e, lo, hi, dir[7];
    long long tried = 0, passed = 0, nodes = 0, leaves = 0;
    int found_t = 0;
    std::function<bool(M, M, int)> accept;
    // Check the chosen neighbourhood W. Only sites of r may still be erased.
    bool complete(M x, M w, M r, int t, int erase) {
        M b = x | w | r, one = x, two = 0, three = 0;
        int edges = 0;
        for (int j = 0; j < 7; ++j) {
            M f = q.flip(b, j) & b;
            int h = pop(f) / 2;
            if (dir[j] + h < t)
                return false;
            edges += h;
            three |= two & f;
            two |= one & f;
            one |= f;
        }
        if (e + edges + t < target)
            return false;
        if (three) {
            if (!erase)
                return false;
            int v = first(three);
            for (M z = (bit(v) | q.near[v]) & r; z; z &= z - 1)
                if (complete(x, w, r ^ (z & -z), t, erase - 1))
                    return true;
            return false;
        }
        if (accept)
            return accept(x | w, r, erase);
        // Allow excess vertices in this relaxation.
        return true;
    }
    bool select(M r, M x, M available, M w, M hit, int t, int limit) {
        int need = other - t - pop(r) - pop(w);
        if (need > limit || need > pop(available))
            return false;
        if (need <= 0 && complete(x, w, r, t, -need))
            return true;
        if (!limit)
            return false;
        for (; available; available &= available - 1) {
            int v = first(available);
            M adjacent = q.near[v] & x;
            if (!(adjacent & hit) &&
                select(r, x, available & (available - 1), w | bit(v), hit | adjacent, t, limit - 1))
                return true;
        }
        return false;
    }

    // R has no neighbour in the crossing set X. At most u selected
    // opposite vertices can be in its outer neighbourhood.
    bool core(M r, M x, M y1, M y2, int t, int u) {
        ++nodes;
        int k = pop(r), drop = k + t + u - other;
        if (drop < 0)
            return false;
        int edges = 0, lacking = 0;
        M one = 0, two = 0, three = 0, four = 0;
        for (int j = 0; j < 7; ++j) {
            M f = q.flip(r, j) & r;
            int b = dir[j] + pop(f) / 2;
            edges += b;
            lacking += std::max(0, t - b);
            four |= three & f;
            three |= two & f;
            two |= one & f;
            one |= f;
        }
        int spare = edges + 2 * u + t - std::max(target, 8 * t);
        if (spare < 0 || lacking > 2 * u)
            return false;
        if (three) {
            if (drop < 1 || spare < 1)
                return false;
            M hot = four ? four : three;
            int pick = first(hot), deg = four ? 4 : 3;
            if (four) {
                if (spare < 2)
                    return false;
                for (M z = four; z; z &= z - 1) {
                    int v = first(z), d = pop(r & q.near[v]);
                    if (d > deg)
                        pick = v, deg = d;
                }
            }
            if (deg <= spare && core(r ^ bit(pick), x, y1, y2, t, u))
                return true;
            if (drop < deg - 2 || spare < deg - 2)
                return false;
            M around = q.near[pick] & r, other = r ^ around;
            for (M z = around; z; z &= z - 1)
                for (M w = z & (z - 1); w; w &= w - 1)
                    if (core(other | (z & -z) | (w & -w), x, y1, y2, t, u))
                        return true;
            return false;
        }
        M usable = 0, single = 0;
        for (M z = y1 | y2; z; z &= z - 1) {
            int j = first(z);
            if (pop(q.near[j] & r) > drop + int(bool(bit(j) & y1)))
                continue;
            usable |= bit(j);
            if (bit(j) & y1)
                single |= q.near[j] & x;
        }
        int limit = std::min({u, pop(usable), (t + pop(single)) / 2});
        if (k + t + limit < other || spare < 2 * (u - limit) || lacking > 2 * limit)
            return false;
        ++leaves;
        return select(r, x, usable, 0, 0, t, limit);
    }
    // y, pairs, triples are the outside addresses having at least
    // one, two and three neighbours in X respectively.
    bool terminal(M x, M y, M pairs, M triples, int t) {
        ++tried;
        if (pop(y) > 128 - N + 2 * t)
            return false;
        M single = y ^ pairs, both = pairs ^ triples, r = ~(a | y);
        int u = std::min(t, pop(single | both));
        if (both) {
            M covered = 0;
            for (int j = 0; j < 7; ++j)
                covered |= q.flip(single, j);
            u = std::min(u, (t + pop(covered & x)) / 2);
        }
        if (pop(r) + u + t < other)
            return false;
        ++passed;
        if (core(r, x, single, both, t, u)) {
            found_t = t;
            return true;
        }
        return false;
    }
    bool choose(M available, M x, M y, M pairs, M triples, int t) {
        if (t >= lo && terminal(x, y, pairs, triples, t))
            return true;
        if (t == hi || pop(y) > 128 - N + 2 * hi)
            return false;
        int count = pop(available);
        for (; available && count + t >= lo; available &= available - 1, --count) {
            int v = first(available);
            M z = q.near[v] & ~a;
            if (choose((available & (available - 1)) & ~q.near[v], x | bit(v), y | z,
                       pairs | (y & z), triples | (pairs & z), t + 1))
                return true;
        }
        return false;
    }

    bool inspect(M w, int size, int count, int lower, int upper) {
        N = size;
        target = N - count;
        other = N - pop(w);
        a = w;
        e = 0;
        M one = 0, two = 0;
        for (int j = 0; j < 7; ++j) {
            M f = a & q.flip(a, j);
            two |= one & f;
            one |= f;
            e += (dir[j] = pop(f) / 2);
        }
        lo = lower;
        hi = std::min(upper, pop(a ^ two));
        return lo <= hi && choose(a ^ two, 0, 0, 0, 0, 0);
    }
};
