// Exact extension of a prescribed set on one colour in the nine-cube.
// Input is a deletion count, a set size and that many original vertex labels.
// See README.md for the two endpoint cases and completeness proof.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <memory>
#include <vector>
#if defined(__AVX2__) && !defined(SCALAR_ONLY)
#include <immintrin.h>
#define VECTOR_SCREEN
#endif

using namespace std;
using U = uint64_t;
using B = unsigned char;
constexpr int HUB = 256;
// A colour and eight low bits identify a vertex. Flipping bit 8 changes
// only the colour, so its effect on the compressed address is zero.
constexpr int bit[9] = {1, 2, 4, 8, 16, 32, 64, 128, 0};

int expand(int x, int color) { return x ^ (((popcount(unsigned(x)) & 1) ^ color) << 8); }
void verify(const vector<int> &p) {
    for (int i = 0; i < (int)p.size(); i++)
        for (int j = 0; j < i; j++)
            if (p[i] == p[j] || ((popcount(unsigned(p[i] ^ p[j])) == 1) != (j + 1 == i)))
                abort();
}
struct Info {
    int count, a, b;
};
Info table[512];
struct Mask {
    U a[4]{};
    void set(int x) { a[x >> 6] |= 1ULL << (x & 63); }
    bool contains(int x) const { return (a[x >> 6] >> (x & 63)) & 1; }
};
void init() {
    for (int m = 0; m < 512; m++) {
        int a = m & -m, b = (m - a) & -(m - a);
        table[m] = {popcount(unsigned(m)), a ? bit[countr_zero(unsigned(a))] : 0,
                    b ? bit[countr_zero(unsigned(b))] : 0};
    }
}
struct Census {
    U omissions = 0, viable = 0, states = 0, graphs = 0, tests = 0, labels = 0, steps = 0;
};
// A single hub closes a Hamiltonian path on the selected colour.
// Each ordinary edge remembers every opposite-colour label realising
// that pair. A hub edge with label -1 uses no extra end vertex.
struct Cycle {
    int n, required, color;
    Census *stats;

    int sites[257], degree[257], freecount[257], forced[257], edges, inc[257][257];
    struct Edge {
        int a, b, labels[9], count, state;
    };
    Edge e[600];
    int undo[600], top;
    int order[258], link[258];
    int other(int id, int x) const { return e[id].a ^ e[id].b ^ x; }
    void add(int a, int b, int label) {
        for (int k = 0; k < degree[a]; k++) {
            int id = inc[a][k];
            if (other(id, a) == b) {
                e[id].labels[e[id].count++] = label;
                return;
            }
        }
        int id = edges++;
        inc[a][degree[a]++] = id;
        inc[b][degree[b]++] = id;
        e[id] = {a, b, {label}, 1, 0};
    }
    // State 0 is undecided, 1 is retained and 2 is excluded.
    bool force(int id, int state) {
        if (e[id].state)
            return e[id].state == state;
        int x = e[id].a, y = e[id].b;
        e[id].state = state;
        undo[top++] = id;
        freecount[x]--;
        freecount[y]--;
        if (state == 1) {
            forced[x]++;
            forced[y]++;
        }
        return check(x) && check(y);
    }
    bool check(int x) {
        int f = forced[x], r = freecount[x];
        if (f > 2 || f + r < 2)
            return false;
        if (r && (f == 2 || f + r == 2)) {
            int state = f == 2 ? 2 : 1;
            for (int i = 0; i < degree[x]; i++) {
                int id = inc[x][i];
                if (!e[id].state && !force(id, state))
                    return false;
            }
        }
        return true;
    }
    void restore(int mark) {
        while (top > mark) {
            int id = undo[--top], x = e[id].a, y = e[id].b;
            freecount[x]++;
            freecount[y]++;
            if (e[id].state == 1) {
                forced[x]--;
                forced[y]--;
            }
            e[id].state = 0;
        }
    }
    void witness(vector<int> &p, int i, int last) {
        if (i == n) {
            if (last >= 0)
                p.push_back(expand(last, color ^ 1));
            stats->labels++;
            verify(p);
            cout << "P " << p.front() << " ";
            for (size_t k = 1; k < p.size(); ++k)
                cout << countr_zero(unsigned(p[k - 1] ^ p[k]));
            cout << '\n';
            if (p.size() >= 193) {
                cout.flush();
                exit(0);
            }
            if (last >= 0)
                p.pop_back();
            return;
        }
        const auto &r = e[link[i]];
        for (int k = 0; k < r.count; k++) {
            p.push_back(expand(r.labels[k], color ^ 1));
            p.push_back(expand(order[i + 1], color));
            witness(p, i + 1, last);
            p.pop_back();
            p.pop_back();
        }
    }
    // All degrees are now two. Following the hub component distinguishes
    // a spanning cycle from a disconnected union of smaller cycles.
    void report() {
        int x = HUB, prev = -1, i = 0;
        do {
            int j = 0;
            while (inc[x][j] == prev || e[inc[x][j]].state != 1)
                j++;
            int id = inc[x][j];
            link[i] = id;
            x = other(id, x);
            prev = id;
            order[++i] = x;
        } while (x != HUB);
        if (i != n + 1)
            return;
        const auto &a = e[link[0]], &b = e[link[n]];
        bool left = a.labels[0] >= 0, right = b.labels[0] >= 0;
        if (int(left) + int(right) < required)
            return;
        vector<int> p;
        for (int i = 0; i < a.count; i++)
            for (int j = 0; j < b.count; j++) {
                if (left)
                    p.push_back(expand(a.labels[i], color ^ 1));
                p.push_back(expand(order[1], color));
                witness(p, 1, b.labels[j]);
                p.clear();
            }
    }
    void branch() {
        stats->steps++;
        int pick = -1, best = 300;
        for (int i = 0; i < n; i++) {
            int x = sites[i];
            if (freecount[x] && freecount[x] < best) {
                pick = x;
                best = freecount[x];
                if (best == 2)
                    break;
            }
        }
        if (pick < 0) {
            report();
            return;
        }
        int j = 0;
        while (e[inc[pick][j]].state)
            j++;
        int id = inc[pick][j], m = top;
        for (int flag = 1; flag <= 2; flag++) {
            if (force(id, flag))
                branch();
            restore(m);
        }
    }
    void run(const int *masks, const bool *on, int size, int need) {
        stats->graphs++;
        n = 0;
        required = need;
        edges = 0;
        top = 0;
        memset(degree, 0, sizeof(degree));
        for (int i = 0; i < 256; i++)
            if (on[i])
                sites[n++] = i;
        if (n != size)
            abort();
        sites[n] = HUB;
        for (int t = 0; t < 256; t++) {
            const auto &s = table[masks[t]];
            if (s.count == 2)
                add(t ^ s.a, t ^ s.b, t);
            if (s.count == 1)
                add(t ^ s.a, HUB, t);
        }
        int ports = degree[HUB];
        if (ports < need)
            return;
        for (int i = 0; i < n; i++) {
            int x = sites[i];
            if (!degree[x])
                return;
            if (need < 2) {
                int j = 0;
                while (j < degree[x] && other(inc[x][j], x) != HUB)
                    j++;
                if (j == degree[x])
                    add(x, HUB, -1);
            }
            if (degree[x] < 2)
                return;
        }
        stats->tests++;
        for (int i = 0; i <= n; i++) {
            int x = sites[i];
            freecount[x] = degree[x];
            forced[x] = 0;
        }
        for (int i = 0; i <= n; i++)
            if (!check(sites[i]))
                return;
        branch();
    }
};

struct Search {
    int base[96], masks[256], capacity[256], ones = 0, size = 0;
    int original;
    Mask outside;
    bool on[256]{};
    Cycle cy;
    Census stats;
    int viable[256], count, strong, first_ordinary, added_ends = 0;
    alignas(32) unsigned char costs[256], screen[256];
    // masks[y] is a nine-bit set of the selected neighbours of y.
    // capacity[x] counts singleton contacts and distinct pair partners.
    // When a label has exactly two neighbours at offsets a,b, the other
    // possible label for this pair is y XOR a XOR b, with the same mask.
    void gain(int x) {
        ones -= capacity[x] == 1;
        capacity[x]++;
    }
    void lose(int x) {
        capacity[x]--;
        ones += capacity[x] == 1;
    }
    void remove(int x) {
        on[x] = false;
        size--;
        ones -= capacity[x] == 1;
        for (int i = 0; i < 9; i++) {
            int y = x ^ bit[i];
            int m = masks[y] ^= 1 << i;
            auto s = table[m];
            if (s.count == 1) {
                int z = x ^ s.a;
                if (masks[z] == (m | (1 << i)))
                    gain(y ^ s.a);
            }
            if (s.count == 2 && masks[y ^ s.a ^ s.b] != m) {
                gain(y ^ s.a);
                gain(y ^ s.b);
            }
        }
    }
    void insert(int x) {
        int c = 0;
        for (int i = 0; i < 9; i++) {
            int y = x ^ bit[i], m = masks[y];
            auto s = table[m];
            if (s.count == 0)
                c++;
            if (s.count == 1) {
                int z = x ^ s.a;
                if (masks[z] == (m | (1 << i)))
                    lose(y ^ s.a);
                else
                    c++;
            }
            if (s.count == 2 && masks[y ^ s.a ^ s.b] != m) {
                lose(y ^ s.a);
                lose(y ^ s.b);
            }
            masks[y] = m | (1 << i);
        }
        on[x] = true;
        size++;
        ones += c == 1;
        capacity[x] = c;
    }

    // Visit one additional site and undo all its effects, including partial
    // updates when the degree test fails before all nine labels are processed.
    void attempt(int x, int next) {
        int saved = ones, c = 0, n = 0, i = 0, old_ends = added_ends;
        B losses[18];
        auto hit = [&](int v) {
            if (capacity[v] == 1 || (capacity[v] == 2 && ++ones > 2))
                return false;
            if (--capacity[v] == 1 && outside.contains(v))
                added_ends++;
            losses[n++] = v;
            return true;
        };
        for (; i < 9; i++) {
            int y = x ^ bit[i], m = masks[y];
            auto s = table[m];
            if (s.count == 0)
                c++;
            if (s.count == 1) {
                if (masks[x ^ s.a] == (m | (1 << i))) {
                    if (!hit(y ^ s.a))
                        break;
                } else
                    c++;
            }
            if (s.count == 2 && masks[y ^ s.a ^ s.b] != m) {
                if (!hit(y ^ s.a) || !hit(y ^ s.b))
                    break;
            }
            masks[y] = m | (1 << i);
        }
        if (i == 9 && c && ones + (c == 1) <= 2) {
            ones += c == 1;
            added_ends += c == 1;
            on[x] = true;
            size++;
            capacity[x] = c;
            extend(next);
            on[x] = false;
            size--;
        }
        while (n)
            capacity[losses[--n]]++;
        while (i > 0) {
            --i;
            masks[x ^ bit[i]] ^= 1 << i;
        }
        ones = saved;
        added_ends = old_ends;
    }
    void extend(int start) {
        stats.states++;
        if (size == 96 && ones <= 1)
            cy.run(masks, on, size, 1);
        if (size >= 97 && !added_ends)
            cy.run(masks, on, size, 0);
        // Branches for 191 may use one forced endpoint on this colour.
        // A longer minimal counterexample has both endpoints in the core.
        // Sites with at most one contact can therefore be added only last,
        // at size 95 in the first case.
        if (start > strong)
            return;
        for (int k = start; k < strong; k++) {
            int u = size + strong - k;
            bool longer = !added_ends && u >= 97;
            bool record = size < 96 && ones <= 1 && k >= first_ordinary &&
                          (u >= 96 || (u == 95 && count > strong && !ones));
            if (longer || record)
                attempt(viable[k], k + 1);
        }
        if (size == 95 && !ones)
            for (int k = strong; k < count; k++)
                attempt(viable[k], k + 1);
    }
    // At the root of one deletion case, form bounds for every outside x.
    // The low nibble counts available labels (at most nine). Each old
    // low-capacity incidence lost by x contributes 16. Thus the high nibble
    // is a lower bound on additional forced endpoints. Wrapping in a byte
    // only weakens that bound. Exact capacities are tested in attempt().
    void screen_all() {
        for (int y = 0; y < 256; y++) {
            int m = masks[y];
            auto s = table[m];
            int cost = s.count <= 1;
            if (s.count == 2 && masks[y ^ s.a ^ s.b] != m) {
                int a = capacity[y ^ s.a], b = capacity[y ^ s.b];
                cost = 16 * ((a <= 2) + (b <= 2));
            }
            costs[y] = B(cost);
        }
#ifdef VECTOR_SCREEN
        __m256i src[8], dst[8];
        memcpy(src, costs, sizeof(src));
        // Sum addresses XOR 0, 1, 2, 4, 8, 16, 32, 64 and 128 in parallel.
        const __m256i r1 = _mm256_setr_epi8(1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 1,
                                            0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14);
        for (int i = 0; i < 8; i++) {
            auto v = src[i];
            auto a = _mm256_add_epi8(v, _mm256_shuffle_epi8(v, r1));
            auto b = _mm256_add_epi8(_mm256_shufflehi_epi16(_mm256_shufflelo_epi16(v, 0xb1), 0xb1),
                                     _mm256_shuffle_epi32(v, 0xb1));
            auto c =
                _mm256_add_epi8(_mm256_shuffle_epi32(v, 0x4e), _mm256_permute2x128_si256(v, v, 1));
            auto d = _mm256_add_epi8(src[i ^ 1], src[i ^ 2]);
            dst[i] = _mm256_add_epi8(src[i ^ 4],
                                     _mm256_add_epi8(_mm256_add_epi8(a, b), _mm256_add_epi8(c, d)));
        }
        memcpy(screen, dst, sizeof(dst));
#else
        for (int x = 0; x < 256; x++) {
            int v = 0;
            for (int h : bit)
                v += costs[x ^ h];
            screen[x] = B(v);
        }
#endif
    }
    void examine() {
        stats.omissions++;

        screen_all();
        int weak[256], costly[256], nweak = 0, ncost = 0;
        strong = 0;
        for (int j = 0; j < 4; j++) {
            U w = outside.a[j];
#ifdef VECTOR_SCREEN
            __m256i dst[2];
            memcpy(dst, screen + 64 * j, sizeof(dst));
            auto eligible = [&](__m256i u) {
                auto r = _mm256_cmpeq_epi8(_mm256_and_si256(u, _mm256_set1_epi8(15)),
                                           _mm256_setzero_si256());
                auto s = _mm256_cmpgt_epi8(_mm256_xor_si256(u, _mm256_set1_epi8(-128)),
                                           _mm256_set1_epi8(16 * (3 - ones) - 129));
                return unsigned(~_mm256_movemask_epi8(_mm256_or_si256(r, s)));
            };
            w &= U(eligible(dst[0])) | (U(eligible(dst[1])) << 32);
#endif
            for (; w; w &= w - 1) {
                int x = j * 64 + countr_zero(w);
                int a = screen[x] & 15, loss = screen[x] >> 4;
                if (a == 0 || loss + ones + (a == 1) > 2)
                    continue;
                if (a <= 1) {
                    if (!loss)
                        weak[nweak++] = x;
                } else if (loss + ones > 1)
                    costly[ncost++] = x;
                else
                    viable[strong++] = x;
            }
        }
        if (size + strong + ncost < 97 && (ones > 1 || size + strong + (nweak && !ones) < 96))
            return;
        if (size + strong + ncost < 97)
            ncost = 0;
        // Try two-endpoint costs first, ordinary sites next, and finally
        // the sites that could only serve as a single endpoint.
        first_ordinary = ncost;
        for (int k = strong; k > 0; --k)
            viable[k - 1 + ncost] = viable[k - 1];
        for (int k = 0; k < ncost; k++)
            viable[k] = costly[k];
        strong += ncost;
        count = strong + nweak;
        for (int k = 0; k < nweak; k++)
            viable[strong + k] = weak[k];
        stats.viable++;
        extend(0);
    }
    void drop(int from, int left) {
        if (!left) {
            examine();
            return;
        }
        for (int i = from; i <= original - left; i++) {
            remove(base[i]);
            drop(i + 1, left - 1);
            insert(base[i]);
        }
    }
    void setup(const vector<int> &row) {
        original = (int)row.size();
        cy.color = popcount(unsigned(row[0])) & 1;
        stats = {};
        cy.stats = &stats;
        memset(capacity, 0, sizeof(capacity));
        memset(masks, 0, sizeof(masks));
        ones = size = 0;
        outside = {};
        memset(on, 0, sizeof(on));
        for (int i = 0; i < original; i++) {
            int y = row[i];
            if (y < 0 || y >= 512 || (popcount(unsigned(y)) & 1) != cy.color || on[y & 255])
                abort();
            base[i] = y & 255;
            insert(base[i]);
        }
        for (int i = 0; i < original; i++)
            if (capacity[base[i]] < 1)
                abort();
        if (ones > 2)
            abort();
        for (int x = 0; x < 256; x++)
            if (!on[x])
                outside.set(x);
    }
};

int main() {
    init();
    int n, k;
    if (!(cin >> k >> n) || n < 2 || n > 96 || k < 0 || k > n - 2)
        return 1;
    vector<int> row(n);
    for (int &x : row)
        if (!(cin >> x))
            return 1;
    auto search = make_unique<Search>();
    search->setup(row);
    search->drop(0, k);
    const auto &r = search->stats;
    cout << "R " << r.omissions << " " << r.viable << " " << r.states << " " << r.graphs << " "
         << r.tests << " " << r.steps << " " << r.labels << '\n';
}
