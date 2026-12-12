#include "forest.hpp"
#include <set>

#include <stdexcept>

using namespace std;
struct Face {
    U mask, full;
    int edges;
};
int components(M s, int dim) {
    int count = 0;
    while (s) {
        ++count;
        M layer = s & -s;
        s ^= layer;
        while (layer) {
            M more = 0;
            for (int j = 0; j < dim; ++j)
                more |= q.flip(layer, j);
            layer = more & s;
            s ^= layer;
        }
    }
    return count;
}
Face describe(U s, int dim) {
    U one = 0, two = 0;
    for (int j = 0; j < dim; ++j) {
        U adj = U(q.flip(s, j)) & s;
        if (two & adj)
            return {s, 0, -1};
        two |= one & adj;
        one |= adj;
    }
    int e = (popcount(one) + popcount(two)) / 2;
    if (components(s, dim) != popcount(s) - e)
        return {s, 0, -1};
    return {s, two, e};
}
vector<Face> four[9];
void make_four() {
    for (U m = 0; m < 65536; ++m) {
        Face r = describe(m, 4);
        if (r.edges < 0)
            continue;
        if (popcount(m) > 8)
            throw runtime_error("Q4 bound");
        four[popcount(m)].push_back(r);
    }
}
// All acceptable images of a five-face next to a prescribed set.
// Intersections increase the degree on both sides by one.
struct Row {
    unsigned mask, blocked;
    int score;
};
vector<Row> layer(unsigned base, unsigned forbidden, int n) {
    vector<Row> out;
    for (int k = max(0, n - 8); k <= min(8, n); ++k) {
        vector<Face> right;
        for (auto y : four[n - k])
            if (!(y.mask & (forbidden >> 16)) && !(y.full & (base >> 16)))
                right.push_back(y);
        for (auto x : four[k]) {
            if ((x.mask & forbidden) || (x.full & base))
                continue;
            for (auto y : right) {
                if ((x.mask & y.full) || (x.full & y.mask))
                    continue;
                unsigned s = unsigned(x.mask | (y.mask << 16));
                unsigned meet = unsigned(x.mask & y.mask);
                unsigned full = unsigned(x.full | (y.full << 16));
                unsigned adj = 0;
                for (int j = 0; j < 4; ++j)
                    adj |= unsigned(q.flip(s, j));
                full |= (meet | (meet << 16)) & adj;
                if (full & base)
                    continue;
                int e = x.edges + y.edges + popcount(meet);
                if (components(s, 5) != n - e)
                    continue;
                unsigned blocked = full | (base & s & (adj | meet | (meet << 16)));
                out.push_back({s, blocked, e + popcount(s & base)});
            }
        }
    }
    return out;
}
// Collapse only actual isometries. A noncanonical choice would merely repeat work.
U normal(U s, int dim) {
    // Translate a selected point of maximum internal degree to zero.
    int best = -1;
    for (U z = s; z; z &= z - 1)
        best = max(best, pop(q.near[countr_zero(z)] & s));
    U ans = ~U(0);
    for (U z = s; z; z &= z - 1) {
        int x = countr_zero(z);
        if (pop(q.near[x] & s) != best)
            continue;
        U b = s;
        for (int j = 0; j < dim; ++j)
            if (x >> j & 1)
                b = U(q.flip(b, j));
        vector<int> order(dim);
        iota(order.begin(), order.end(), 0);
        array<array<int, 7>, 6> sig{};
        for (int j = 0; j < dim; ++j) {
            sig[j][0] = pop(b & q.low[j]);
            for (int i = 0; i < dim; ++i)
                sig[j][1 + i] = pop(b & q.low[j] & q.low[i]);
            sort(sig[j].begin() + 1, sig[j].end());
        }
        auto less = [&](int i, int j) { return sig[i] < sig[j]; };
        sort(order.begin(), order.begin() + dim, less);

        for (int l = 0, r = 0; l < dim; l = r) {
            for (r = l + 1; r < dim && sig[order[l]] == sig[order[r]]; ++r) {
            }
            sort(order.begin() + l, order.begin() + r);
        }
        while (true) {
            int map[64] = {};
            for (int j = 0; j < dim; ++j)
                map[1 << order[j]] = 1 << j;
            U image = 0;
            for (int i = 0; i < (1 << dim); ++i) {
                if (i)
                    map[i] = map[i & (i - 1)] | map[i & -i];
                if (b >> i & 1)
                    image |= U(1) << map[i];
            }
            ans = min(ans, image);
            int l = 0;
            for (int r = 0; l < dim; l = r) {
                for (r = l + 1; r < dim && sig[order[l]] == sig[order[r]]; ++r) {
                }
                if (next_permutation(order.begin() + l, order.begin() + r))
                    break;
            }
            if (l == dim)
                break;
        }
    }
    return ans;
}
vector<Face> make_six(int minsize) {
    set<U> five, six;
    for (int p = (minsize + 1) / 2; p <= 16; ++p)
        for (auto x : layer(0, 0, p))
            five.insert(normal(x.mask, 5));
    for (U s : five) {
        Face a = describe(s, 5);
        for (int n = minsize - popcount(s); n <= popcount(s); ++n) {
            for (auto y : layer(unsigned(s), unsigned(a.full), n)) {
                U b = s | (U(y.mask) << 32);
                if (components(b, 6) != popcount(b) - a.edges - y.score)
                    continue;
                six.insert(normal(b, 6));
            }
        }
    }
    vector<Face> result;
    for (int n = 32; n >= minsize; --n) {
        int k = 0;
        for (U s : six)
            if (popcount(s) == n) {
                result.push_back(describe(s, 6));
                ++k;
            }
        cout << "Q6 " << n << " representatives " << k << endl;
        const int expected[] = {1939, 198, 18, 6};
        if (k != expected[n - 29])
            throw runtime_error("six-face count");
    }
    return result;
}

// A column is inadmissible if an occupied address of one row is
// blocked in the other. Index each type of conflict by address.
template <class Callback>
void product(const vector<Row> &L, const vector<Row> &R, int minimum, Callback join) {

#ifdef DIRECT
    (void)minimum;
    for (auto x : L)
        for (auto y : R)
            join(x, y);
    return;
#endif
    if (R.size() < 48) {
        for (auto x : L)
            for (auto y : R)
                join(x, y);
        return;
    }
    int m = (R.size() + 63) / 64;
    vector<U> occ(32 * m), blocked(32 * m);
    int best = 0;
    for (int j = 0; j < int(R.size()); ++j) {
        auto y = R[j];
        best = max(best, y.score);
        for (unsigned b = y.mask; b; b &= b - 1)
            occ[countr_zero(b) * m + j / 64] |= U(1) << (j % 64);
        for (unsigned b = y.blocked; b; b &= b - 1)
            blocked[countr_zero(b) * m + j / 64] |= U(1) << (j % 64);
    }
    for (auto x : L) {
        if (x.score + popcount(x.mask & ~x.blocked) + best < minimum)
            continue;
        const U *rows[32];
        int n = 0;
        for (unsigned b = x.blocked; b; b &= b - 1)
            rows[n++] = occ.data() + countr_zero(b) * m;
        for (unsigned b = x.mask & ~x.blocked; b; b &= b - 1)
            rows[n++] = blocked.data() + countr_zero(b) * m;
        for (int k = 0; k < m; ++k) {
            U allow = ~U(0);
            for (int j = 0; j < n && allow; ++j)
                allow &= ~rows[j][k];
            for (; allow; allow &= allow - 1) {
                unsigned r = 64 * k + countr_zero(allow);
                if (r < R.size())
                    join(x, R[r]);
            }
        }
    }
}
// Permute axes, then enumerate translations in Gray order.
struct Action {
    unsigned perm[64]{};
    U operator()(U s) const {
        U r = 0;
        for (; s; s &= s - 1)
            r |= U(1) << perm[countr_zero(s)];
        return r;
    }
};
vector<Action> group;
void stabilize(U a) {
    group.clear();
    array<int, 6> order = {0, 1, 2, 3, 4, 5};
    do {
        Action p;
        for (int j = 0; j < 6; ++j)
            p.perm[1 << j] = 1 << order[j];
        for (int i = 1; i < 64; ++i)
            p.perm[i] = p.perm[i & (i - 1)] | p.perm[i & -i];
        U image = p(a);
        for (unsigned k = 0; k < 64; ++k) {
            if (k)
                image = U(q.flip(image, countr_zero(k)));
            if (image != a)
                continue;
            Action f = p;
            unsigned offset = k ^ (k >> 1);
            for (auto &b : f.perm)
                b ^= offset;
            if (f(a) != a)
                throw runtime_error("bad symmetry");
            group.push_back(f);
        }
    } while (next_permutation(order.begin(), order.end()));
}
bool representative(U x) {
    for (const auto &f : group)
        if (f(x) < x)
            return false;
    return true;
}

// Emit every qualifying seven-face with a as its marked largest section.
template <class Visitor> void enumerate(Face a, int n, int threshold, Visitor visit) {
    int p = popcount(a.mask), r = n - p;
    if (r > p)
        return;
    // a is a largest Q6 section. The two new rows fill the opposite
    // section. Neither row can make its parallel section larger than p.

    unsigned low = unsigned(a.mask), high = unsigned(a.mask >> 32);
    for (int k = r - popcount(low); k <= popcount(high); ++k) {
        auto L = layer(low, unsigned(a.full), k);
        if (L.empty())
            continue;
        auto R = layer(high, unsigned(a.full >> 32), r - k);
        if (R.empty())
            continue;

        auto join = [&](Row x, Row y) {
            if ((x.blocked & y.mask) || (x.mask & y.blocked))
                return;
            int e = a.edges + x.score + y.score + popcount(x.mask & y.mask);
            if (e < threshold)
                return;
            M w = a.mask | (M(x.mask) << 64) | (M(y.mask) << 96);
            bool keep = true;
            for (int j = 0; j < 5; ++j) {
                int h = pop(w & q.low[j]);
                if (h > p || n - h > p) {
                    keep = false;
                    break;
                }
            }
            if (!keep || components(w, 7) != n - e)
                return;

            visit(w, e);
        };
        product(L, R, threshold - a.edges, join);
    }
}
struct Check {
    Test test;
    long long seen[65]{}, open[65]{};
    int minimum[65]{};
    void check(Face a, int n) {
        if (n != 57)
            stabilize(a.mask);
        enumerate(a, n, minimum[n], [&](M w, int e) {
            ++seen[n];
            if (n == 57 ? e > 48 : test.test(w, n == 58 ? 48 : 100)) {
                ++open[n];
                if (open[n] < 30)
                    cout << "open " << n << " " << U(w) << " " << U(w >> 64) << " " << e << endl;
            }
        });
    }
};
#ifndef Q7_LIBRARY
int main() {
    make_four();
    auto six = make_six(29);
    Check obj;
    obj.minimum[57] = 48; // Check the auxiliary lemma, including equality.
    obj.minimum[58] = 42; // The opposite 57 sites give at most 48 of the 90 edges.
    obj.minimum[59] = 35; // The opposite 56 sites give at most 55 edges.
    for (int n = 57; n <= 64; ++n) {
        obj.test.nodes = 0;
        for (auto a : six)
            obj.check(a, n);
        cout << "Q7 " << n << " masks " << obj.seen[n] << " nodes " << obj.test.nodes
             << " survivors " << obj.open[n] << endl;
        if (!obj.seen[n] || obj.open[n])
            return 1;
    }
    cout << "No induced linear forest of order 115 with at most 13 components in Q8.\n";
}
#endif
