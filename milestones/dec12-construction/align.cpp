// Enumerate every maximum-overlap placement for every requested pair.
// Each block union provides an upper bound for the intersections of its members.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Word = uint64_t;
using Mask = array<Word, 8>;
using Low = array<Mask, 64>;
using Perm = array<int, 9>;

void set_bit(Mask &a, int x) { a[x >> 6] |= Word(1) << (x & 63); }
int overlap(const Mask &a, const Mask &b, int hi) {
    int n = 0;
    for (int j = 0; j < 8; j++)
        n += popcount(a[j] & b[j ^ hi]);
    return n;
}
// XOR by each of the low six bits swaps two alternating blocks of bits.
void shifts(const Mask &a, Low &out) {
    out[0] = a;
    for (int step = 1; step < 64; step *= 2) {
        const Word select = ~Word(0) / ((Word(1) << step) + 1);
        for (int t = 0; t < step; t++)
            for (int h = 0; h < 8; h++) {
                Word x = out[t][h];
                out[t + step][h] = ((x & select) << step) | ((x >> step) & select);
            }
    }
}
struct Item {
    int index, shift;
    Mask vertices;
};
struct Block {
    vector<Item> items;
    Mask cover{};
};
static array<Low, 131> base, images;
static array<bool, 131> ready;
vector<Block> group(int first, int end, int limit) {
    vector<Block> groups;
    vector<int> todo(end - first);
    iota(todo.begin(), todo.end(), first);
    while (!todo.empty()) {
        Block g;
        int size = 0;
        while (!todo.empty()) {
            int best = -1, id = -1, shift = 0;
            for (int i : todo)
                for (int t = 0; t < 512; t++) {
                    int n = overlap(g.cover, base[i][t & 63], t >> 6);
                    if (n > best) {
                        best = n;
                        id = i;
                        shift = t;
                    }
                }
            if (size + 192 - best > limit)
                break;
            Item item{id, shift, {}};
            for (int h = 0; h < 8; h++) {
                item.vertices[h] = base[id][shift & 63][h ^ (shift >> 6)];
                g.cover[h] |= item.vertices[h];
            }
            g.items.push_back(item);
            todo.erase(find(todo.begin(), todo.end(), id));
            size += 192 - best;
        }
        groups.push_back(g);
    }
    sort(groups.begin(), groups.end(),
         [](auto &a, auto &b) { return a.items.size() > b.items.size(); });
    return groups;
}
int permuted[512];
Mask apply_map(const Mask &a) {
    Mask b{};
    for (int j = 0; j < 8; j++)
        for (Word m = a[j]; m; m &= m - 1)
            set_bit(b, permuted[j * 64 + countr_zero(m)]);
    return b;
}
struct Frame {
    int shift;
    Perm p;
};
struct Record {
    int best = 0;
    vector<Frame> maps;
};
static Record record[131][131];
void compare(const Block &a, const Block &b, const Low &env, const Perm &p, int threshold) {
    for (int t = 0; t < 512; t++) {
        const int lo = t & 63, hi = t >> 6;
        if (overlap(a.cover, env[lo], hi) < threshold)
            continue;
        for (const auto &x : a.items) {
            if (overlap(x.vertices, env[lo], hi) < threshold)
                continue;
            for (const auto &y : b.items) {
                int i = x.index, j = y.index;
                if (&a == &b && i >= j)
                    continue;
                if (!ready[j]) {
                    shifts(apply_map(y.vertices), images[j]);
                    ready[j] = true;
                }
                int n = overlap(x.vertices, images[j][lo], hi);
                if (n < threshold)
                    continue;
                Record &r = record[min(i, j)][max(i, j)];
                if (n < r.best)
                    continue;
                if (n > r.best) {
                    r.best = n;
                    r.maps.clear();
                }
                int h = t ^ x.shift ^ permuted[y.shift];
                if (i < j)
                    r.maps.push_back({h, p});
                else {
                    Perm inv{};
                    int v = 0;
                    for (int k = 0; k < 9; k++) {
                        inv[p[k]] = k;
                        v |= ((h >> p[k]) & 1) << k;
                    }
                    r.maps.push_back({v, inv});
                }
            }
        }
    }
}
int main() {
    for (int i = 0; i < 131; i++) {
        Mask raw{};
        for (int k = 0; k < 192; k++) {
            int x;
            if (!(cin >> x) || x < 0 || x >= 512)
                return 1;
            set_bit(raw, x);
        }
        if (overlap(raw, raw, 0) != 192)
            return 1;
        shifts(raw, base[i]);
    }
    auto left = group(0, 127, 221);
    auto right = group(127, 131, 221);
    Perm p{0, 1, 2, 3, 4, 5, 6, 7, 8};
    do {
        for (int i = 0; i < 9; i++)
            for (int x = 0; x < (1 << i); x++)
                permuted[x + (1 << i)] = permuted[x] | (1 << p[i]);
        ready.fill(false);
        for (int k = 0; k < 2; k++) {
            const auto &sets = k ? right : left;
            for (int j = 0; j < (int)sets.size(); j++) {
                Low env;
                shifts(apply_map(sets[j].cover), env);
                if (k)
                    for (const auto &a : left)
                        compare(a, sets[j], env, p, 125);
                for (int i = 0; i <= j; i++)
                    compare(sets[i], sets[j], env, p, 165);
            }
        }
    } while (next_permutation(p.begin(), p.end()));
    for (int i = 0; i < 131; i++)
        for (int j = i + 1; j < 131; j++) {
            const auto &r = record[i][j];
            if (r.maps.empty()) {
                cerr << "Threshold too high for " << i << " " << j << endl;
                return 2;
            }
            for (const auto &m : r.maps) {
                cout << i << " " << j << " " << r.best << " " << m.shift << " ";
                for (int x : m.p)
                    cout << x;
                cout << '\n';
            }
        }
}
