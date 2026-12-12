// Classify extremal Q7 forests and test the weighted 56+57 split of Q8.
#include <map>
#include <string>
#define Q7_LIBRARY
#include "../dec12-facets/proof.cpp"
#include "canon.hpp"
#include "overlap.hpp"
#include "rich.hpp"

// Check each forest directly by all pairs and a disjoint-set forest.
vector<int> validate(M w, int n, int e) {
    int v[128], d[128]{}, parent[128], k = 0, m = 0;
    for (int i = 0; i < 128; ++i)
        if (w >> i & 1) {
            parent[k] = k;
            v[k++] = i;
        }
    if (k != n)
        throw runtime_error("wrong order");
    auto root = [&](int i) {
        while (parent[i] != i)
            i = parent[i];
        return i;
    };
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j)
            if (has_single_bit(unsigned(v[i] ^ v[j]))) {
                ++m;
                if (++d[i] > 2 || ++d[j] > 2)
                    throw runtime_error("degree above two");
                int a = root(i), b = root(j);
                if (a == b)
                    throw runtime_error("cycle");
                parent[a] = b;
            }
    if (m != e)
        throw runtime_error("wrong edge count");
    vector<int> sizes(n);
    for (int i = 0; i < n; ++i)
        ++sizes[root(i)];
    sort(sizes.begin(), sizes.end());
    sizes.erase(sizes.begin(), lower_bound(sizes.begin(), sizes.end(), 1));
    return sizes;
}

int main(int argc, char **argv) {
    bool list = argc > 1 && string(argv[1]) == "--list";
    make_four();
    auto six = rich::hosts();
    if (six.size() != 24326)
        throw runtime_error("six-face count");
    Overlap test;
    set<M> sharp[65];
    for (int n = 55; n <= 64; ++n) {
        int threshold = n == 55 ? 51 : n == 56 ? 47 : 48;
        int expected = n == 56 ? 52 : threshold;
        int classes[65]{};
        map<vector<int>, int> distribution;
        long long raw = 0;
        rich::orbits(
            six, n, threshold,
            [&](M w, int e) {
                auto sizes = validate(w, n, e);
                if (e > expected)
                    throw runtime_error("higher edge count");
                ++classes[e];
                if (e == expected) {
                    sharp[n].insert(w);
                    ++distribution[sizes];
                }
                if (n == 56 && test.test(w)) {
                    cerr << "unresolved 56+57 case " << U(w) << " " << U(w >> 64) << endl;
                    throw runtime_error("unresolved extension");
                }
            },
            &raw);
        if (sharp[n].empty())
            throw runtime_error("no witness");
        cout << "Q7 " << n << " masks " << raw << " classes";
        for (int e = threshold; e <= expected; ++e)
            cout << " " << e << "=" << classes[e];
        cout << endl;
        for (auto &[sizes, count] : distribution) {
            cout << "order " << n << " components";
            for (int k : sizes)
                cout << " " << k;
            cout << " classes " << count << endl;
        }
        if (n == 56)
            cout << "56+57 crossing sets " << test.tried << " neighbourhood passes " << test.passed
                 << " nodes " << test.nodes << " survivors 0" << endl;
        if (list)
            for (M w : sharp[n])
                cout << "shape " << n << " " << U(w) << " " << U(w >> 64) << '\n';
    }
    // Delete a leaf (56 to 55), or an isolated vertex (64 down to 57).
    for (int n = 56; n <= 64; ++n) {
        if (n == 57)
            continue;
        set<M> below;
        for (M w : sharp[n])
            for (M z = w; z; z &= z - 1)
                if (pop(q.near[first(z)] & w) == (n == 56 ? 1 : 0))
                    below.insert(rich::canon(w ^ (z & -z)));
        for (M w : below)
            if (!sharp[n - 1].count(w))
                throw runtime_error("missing deletion");
        cout << "from " << n << " to " << n - 1 << " reached " << below.size() << " of "
             << sharp[n - 1].size() << endl;
    }
}
