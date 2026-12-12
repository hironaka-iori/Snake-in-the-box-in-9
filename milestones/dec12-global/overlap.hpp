#pragma once
// A has 56 sites, B has 57. The cut is least used. Test the case
// e(B) <= e(A)-6 and at least 100 total edges in their union.
struct Overlap {
    M a;
    int e, lo, hi, dir[7];
    long long tried = 0, passed = 0, nodes = 0, leaves = 0;
    int found_t = 0;
    // r covers selected sites of B outside A and its crossing neighbourhood.
    // u bounds the number selected in that neighbourhood.
    bool core(M r, M x, M y1, M y2, int t, int u) {
        ++nodes;
        int k = pop(r), drop = k + t + u - 57;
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
        // Each horizontal edge outside r touches one of those u sites.
        int spare = edges + 2 * u + t - std::max(100, 8 * t);
        if (spare < 0 || lacking > 2 * u)
            return false;
        if (three) {
            if (drop < 1 || spare < 1)
                return false;
            M hot = four ? four : three;
            int pick = first(hot), deg = four ? 4 : 3;
            if (four) {
                for (M z = four; z; z &= z - 1) {
                    int v = first(z), d = pop(r & q.near[v]);
                    if (d > deg)
                        pick = v, deg = d;
                }
            }
            // Delete the pivot, or retain every possible pair of neighbours.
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
        // At most drop sites can disappear from r. Sites already touching
        // one or two crossings have room for one or zero neighbours in r.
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
        if (k + t + limit < 57 || spare < 2 * (u - limit) || lacking > 2 * limit)
            return false;
        // Check small residual sets directly. Larger ones remain unresolved.
        if (drop <= 1 && pop(usable) <= 10) {
            for (M w = usable;; w = (w - 1) & usable) {
                int erase = pop(w) + k + t - 57;
                if (pop(w) <= u && erase >= 0) {
                    for (M z = erase ? r : 0;; z &= z - 1) {
                        M b = x | w | (r ^ (z & -z));
                        int f = 0;
                        M one = x, two = 0;
                        bool good = true;
                        for (int j = 0; j < 7; ++j) {
                            M near = q.flip(b, j) & b;
                            int num = pop(near) / 2;
                            if ((two & near) || dir[j] + num < t) {
                                good = false;
                                break;
                            }
                            two |= one & near;
                            one |= near;
                            f += num;
                        }
                        if (good && e + f + t >= 100 && f <= e - 6)
                            return true;
                        if (!z || !(z & (z - 1)))
                            break;
                    }
                }
                if (!w)
                    break;
            }
            return false;
        }
        ++leaves;
        return true;
    }
    // y, pairs, triples have at least one, two, three neighbours in x.
    bool terminal(M x, M y, M pairs, M triples, int t) {
        ++tried;
        if (pop(y) > 15 + 2 * t)
            return false;
        M single = y ^ pairs, both = pairs ^ triples, r = ~(a | y);
        int u = std::min(t, pop(single | both));
        if (both) {
            M covered = 0;
            for (int j = 0; j < 7; ++j)
                covered |= q.flip(single, j);
            u = std::min(u, (t + pop(covered & x)) / 2);
        }
        if (pop(r) + u + t < 57)
            return false;
        ++passed;
        if (core(r, x, single, both, t, u)) {
            found_t = t;
            return true;
        }
        return false;
    }
    // Adjacent crossing addresses would create a square.
    bool choose(M available, M x, M y, M pairs, M triples, int t) {
        if (t >= lo && terminal(x, y, pairs, triples, t))
            return true;
        if (t == hi)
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
    bool test(M w) {
        a = w;
        e = 0;
        M one = 0, two = 0;
        for (int j = 0; j < 7; ++j) {
            M f = a & q.flip(a, j);
            two |= one & f;
            one |= f;
            e += (dir[j] = pop(f) / 2);
        }
        lo = 106 - 2 * e;
        hi = 14;
        return choose(a ^ two, 0, 0, 0, 0, 0);
    }
};
