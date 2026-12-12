#pragma once
#include "../dec12-facets/forest.hpp"
#include <stdexcept>

// A fixed 56-site forest is paired with every labelled 56-site partner.
// The shared cut must be least used and the fixed side at least as rich.
struct Balanced {
    int target;
    std::function<void(M, M, int, int)> visit;
    Balanced(int minimum, std::function<void(M, M, int, int)> callback)
        : target(minimum), visit(callback) {}
    M a, ends, iso, x, y1, y2;
    int e, lo, hi, dir[7], t, lower;
    long long tried = 0, passes = 0, nodes = 0, leaves = 0, combinations = 0, visits = 0, pairs = 0,
              forests = 0;

    // In a graph of maximum degree two, the components disjoint from
    // every vertex of degree zero or one are precisely the cycles.
    bool forest(M b, M two) const {
        M left = x ? a : 0, right = b;
        M u = ((ends & ~x) | iso) & left, v = b & ~two;
        while (u | v) {
            left ^= u;
            right ^= v;
            M first = v, second = u;
            for (int j = 0; j < 7; ++j) {
                first |= q.flip(u, j);
                second |= q.flip(v, j);
            }
            u = first & left;
            v = second & right;
        }
        return !(left | right);
    }
    void accept(M b, int eb, M two) {
        if (eb > e)
            return;
        ++pairs;
        if (!forest(b, two))
            return;
        ++forests;
        visit(a, b, t, e + eb + t);
    }
    // If the pivot stays, complete its retained neighbours to a full
    // set of size room by adding the largest missing optional addresses.
    // A chosen optional address smaller than any unchosen one must be
    // retained. The remaining chosen addresses may disappear later.
    // This partitions the solutions even when fewer than room remain.
    template <class Next>
    void pivot(M s, M fixed, int v, int room, int drop, int spare, Next next) {
        M p = bit(v), nbr = q.near[v] & s;
        int d = pop(nbr);
        if (!(fixed & p) && drop >= 1 && spare >= d)
            next(s ^ p, fixed);
        if (drop < d - room || spare < d - room)
            return;
        fixed |= p;
        int k = room - pop(fixed & nbr);
        if (k < 0)
            return;
        M z = nbr & ~fixed, base = s ^ z;
        if (k == 0) {
            next(base, fixed);
        } else if (k == 1) {
            for (; z; z &= z - 1) {
                M u = z & -z;
                next(base | u, fixed | (z != u ? u : 0));
            }
        } else {
            for (; z; z &= z - 1) {
                M u = z & -z, rest = z ^ u;
                for (M w = rest; w; w &= w - 1) {
                    M v = w & -w;
                    next(base | u | v, fixed | (w != v ? u | v : (rest != v ? u : 0)));
                }
            }
        }
    }
    // All crossing-neighbour choices are fixed. Delete only optional
    // sites of the residual core, in increasing order after degree checks.
    void exact(M b, M fixed) {
        ++visits;
        int excess = pop(b) - 56;
        M one = x, two = 0, three = 0;
        int sum = 0;
        for (int j = 0; j < 7; ++j) {
            M f = q.flip(b, j) & b;
            int g = pop(f) / 2;
            if (dir[j] + g < t)
                return;
            sum += g;
            three |= two & f;
            two |= one & f;
            one |= f;
        }
        if (sum < lower)
            return;
        if (three) {
            if (!excess)
                return;
            int p = first(three);
            pivot(b, fixed, p, 2 - int(bool(x & bit(p))), excess, sum - lower,
                  [&](M s, M f) { exact(s, f); });
            return;
        }
        if (!excess) {
            accept(b, sum, two);
            return;
        }
        if (sum - 2 * excess > e)
            return;
        M z = b & ~fixed;
        while (z) {
            M u = z & -z;
            exact(b ^ u, fixed);
            fixed |= u;
            z ^= u;
        }
    }
    // Select the outside neighbours of x. Each crossing may be hit once.
    void select(M r, M fixed, M available, M w, M hit, int limit, int need, int edges) {
        ++combinations;
        if (need > limit || need > pop(available))
            return;
        if (need <= 0 && edges + 2 * pop(w) >= lower)
            exact(x | w | r, fixed | w | x);
        if (!limit)
            return;
        for (; available; available &= available - 1) {
            int v = first(available);
            M adj = q.near[v] & x;
            if (!(adj & hit))
                select(r, fixed, available & (available - 1), w | bit(v), hit | adj, limit - 1,
                       need - 1, edges);
        }
    }
    // r covers the selected sites outside a and the neighbourhood of x.
    // At most u further sites from that neighbourhood can be used.
    void core(M r, M fixed, int u) {
        ++nodes;
        int k = pop(r), drop = k + t + u - 56;
        if (drop < 0)
            return;
        int edges = 0, lacking = 0;
        M one = 0, two = 0, three = 0, four = 0;
        for (int j = 0; j < 7; ++j) {
            M f = q.flip(r, j) & r;
            int b = pop(f) / 2;
            edges += b;
            lacking += std::max(0, t - dir[j] - b);
            four |= three & f;
            three |= two & f;
            two |= one & f;
            one |= f;
        }
        int spare = edges + 2 * u - lower;
        if (spare < 0 || lacking > 2 * u)
            return;
        if (three) {
            if (!drop || !spare)
                return;
            // Deleting a vertex of degree d removes at most 2d-2 units
            // of degree excess when d>=2, at most one otherwise.
            int excess = 2 * edges - pop(one) - pop(two);
            if (excess > 2 * spare || excess > 4 * drop + 8 * std::min(drop, pop(four)))
                return;
            int ev = pop(one & q.even) + pop(two & q.even);
            if (std::min(ev, 2 * edges - excess - ev) + 2 * u < lower)
                return;
            int pick = first(four ? four : three), deg = four ? 4 : 3;
            for (M z = four; z; z &= z - 1) {
                int v = first(z), d = pop(r & q.near[v]);
                if (d > deg)
                    pick = v, deg = d;
            }
            if (excess > 4 * drop + 2 * (deg - 3) * std::min(drop, pop(four)))
                return;
            pivot(r, fixed, pick, 2, drop, spare, [&](M s, M f) { core(s, f, u); });
            return;
        }
        M usable = 0, single = 0;
        for (M z = y1 | y2; z; z &= z - 1) {
            int i = first(z);
            int room = int(bool(bit(i) & y1));
            if (pop(r & q.near[i]) > drop + room || pop(fixed & q.near[i]) > room)
                continue;
            usable |= bit(i);
            if (room)
                single |= q.near[i] & x;
        }
        int limit = std::min({u, pop(usable), (t + pop(single)) / 2});
        if (k + t + limit < 56 || edges + 2 * limit < lower || lacking > 2 * limit)
            return;
        ++leaves;
        select(r, fixed, usable, 0, 0, limit, 56 - k - t, edges);
    }
    // y, multiple and triples have at least one, two and three
    // neighbours in the chosen independent crossing set z.
    void terminal(M z, M y, M multiple, M triples, int count) {
        ++tried;
        if (pop(y) > 16 + 2 * count)
            return;
        t = count;
        x = z;
        y1 = y ^ multiple;
        y2 = multiple ^ triples;
        M r = ~(a | y);
        int u = std::min(t, pop(y1 | y2));
        if (y2) {
            M covered = 0;
            for (int j = 0; j < 7; ++j)
                covered |= q.flip(y1, j);
            u = std::min(u, (t + pop(covered & x)) / 2);
        }
        if (pop(r) + u + t < 56)
            return;
        ++passes;
        lower = std::max(target, 8 * t) - t - e;
        core(r, 0, u);
    }
    void choose(M remaining, M z, M y, M multiple, M triples, int count) {
        if (pop(y) > 16 + 2 * hi)
            return;
        if (count >= lo)
            terminal(z, y, multiple, triples, count);
        if (count >= hi)
            return;
        int left = pop(remaining);
        for (; remaining && left + count >= lo; remaining &= remaining - 1, --left) {
            int v = first(remaining);
            M near = q.near[v] & ~a;
            choose((remaining & (remaining - 1)) & ~q.near[v], z | bit(v), y | near,
                   multiple | (y & near), triples | (multiple & near), count + 1);
        }
    }
    void test(M w) {
        if (pop(w) != 56)
            throw std::runtime_error("expected 56 sites");
        a = w;
        e = 0;
        M one = 0, two = 0;
        for (int j = 0; j < 7; ++j) {
            M f = a & q.flip(a, j);
            two |= one & f;
            one |= f;
            e += (dir[j] = pop(f) / 2);
        }
        lo = std::max({0, target - 2 * e, 2 * (target - 56 - e)});
        hi = std::min({13, 2 * e / 7, 2 * (56 + e) / 15});
        for (int j = 0; j < 7; ++j)
            hi = std::min(hi, (2 * e - dir[j]) / 6);
        if (hi < lo)
            return;
        ends = a ^ two;
        iso = a ^ one;
        choose(ends, 0, 0, 0, 0, 0);
    }
};
