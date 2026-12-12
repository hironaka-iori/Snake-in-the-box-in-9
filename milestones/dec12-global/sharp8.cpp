#include <string>
#define Q7_LIBRARY
#include "../dec12-facets/proof.cpp"
#include "canon.hpp"
#include "pairs.hpp"
#include "shape8.hpp"

// Compare the extremal pairs to a Cartesian check using all translates
// and all coordinate permutations of the order-56 maximisers.
void check_product(const vector<M> &sharp, const set<pair<M, M>> &found) {
    set<pair<M, M>> direct;
    array<int, 7> order{0, 1, 2, 3, 4, 5, 6};
    do {
        int perm[128]{};
        for (int i = 0; i < 7; ++i)
            perm[1 << i] = 1 << order[i];
        for (int v = 1; v < 128; ++v)
            perm[v] = perm[v & (v - 1)] | perm[v & -v];
        for (M b : sharp) {
            M image = 0;
            for (M z = b; z; z &= z - 1)
                image |= bit(perm[first(z)]);
            // Consecutive Gray codes differ at the least set bit of i.
            for (unsigned i = 0; i < 128; ++i) {
                if (i)
                    image = q.flip(image, countr_zero(i));
                for (M a : sharp)
                    if (!(a & image))
                        direct.insert({a, image});
            }
        }
    } while (next_permutation(order.begin(), order.end()));
    if (found != direct)
        throw runtime_error("Cartesian product mismatch");
    cout << "Cartesian pairs " << direct.size() << endl;
}
int main(int argc, char **argv) {
    make_four();
    auto six = rich::hosts();
    set<pair<M, M>> found;
    vector<M> sharp;
    set<shape8::Key> shapes;
    Balanced test{104, [&](M a, M b, int t, int edges) {
                      if (t || edges != 104)
                          throw runtime_error("unexpected edge profile");
                      if (!found.insert({a, b}).second)
                          throw runtime_error("repeated placement");
                      shapes.insert(shape8::canonical(a, b));
                  }};
    long long masks = 0, classes[53]{};
    rich::orbits(
        six, 56, 46,
        [&](M a, int e) {
            if (e > 52)
                throw runtime_error("Q7 edge maximum exceeded");
            ++classes[e];
            if (e == 52)
                sharp.push_back(a);
            test.test(a);
        },
        &masks);
    cout << "Q7 masks " << masks << endl;
    for (int e = 46; e <= 52; ++e)
        cout << "Q7 edges " << e << " shapes " << classes[e] << endl;
    cout << "crossing sets " << test.tried << " passes " << test.passes << " nodes " << test.nodes
         << endl;
    cout << "degree feasible " << test.pairs << " forests " << test.forests << " shapes "
         << shapes.size() << endl;
    int counts[9]{};
    for (auto key : shapes) {
        M a = key[0] | (M(key[1]) << 64), b = key[2] | (M(key[3]) << 64);
        int zero = !(a & b);
        for (int j = 0; j < 7; ++j)
            zero += !((a & q.flip(a, j)) | (b & q.flip(b, j)));
        ++counts[zero];
        if (argc > 1 && string(argv[1]) == "--list")
            cout << "shape " << key[0] << " " << key[1] << " " << key[2] << " " << key[3] << '\n';
    }
    for (int j = 0; j <= 8; ++j)
        if (counts[j])
            cout << "unused " << j << " shapes " << counts[j] << endl;
    if (shapes.size() != 1173 || counts[2] != 15 || counts[3] != 1158)
        throw runtime_error("unexpected classification");
    check_product(sharp, found);
}
