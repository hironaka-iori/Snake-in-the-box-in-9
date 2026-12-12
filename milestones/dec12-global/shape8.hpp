#pragma once
#include "../dec12-facets/forest.hpp"
#include <stdexcept>
namespace shape8 {
using Key = std::array<U, 4>;
// Root at one of the 16 leaves. Its path orders the used directions
// by first appearance. Try all orders of the remaining directions.
Key canonical(M a, M b) {
    if (pop(a) + pop(b) != 112)
        throw std::runtime_error("expected 112 sites");
    bool used[256]{};
    int sites[112], count = 0;
    for (M z = a; z; z &= z - 1)
        used[sites[count++] = first(z)] = true;
    for (M z = b; z; z &= z - 1)
        used[sites[count++] = 128 + first(z)] = true;
    int degree[256]{}, near[256][2]{};
    for (int v : sites)
        for (int j = 0; j < 8; ++j) {
            int u = v ^ (1 << j);
            if (!used[u])
                continue;
            if (degree[v] >= 2)
                throw std::runtime_error("degree above two");
            near[v][degree[v]++] = u;
        }
    Key best{~U(0), ~U(0), ~U(0), ~U(0)};
    int roots = 0;
    for (int root : sites)
        if (degree[root] == 1) {
            ++roots;
            int u = -1, v = root, k = 0, n = 1;
            int order[8], seen = 0;
            for (;;) {
                int w = near[v][0] == u ? near[v][1] : near[v][0];
                if (!(seen & (v ^ w))) {
                    seen |= v ^ w;
                    order[k++] = std::countr_zero(unsigned(v ^ w));
                }
                ++n;
                u = v;
                v = w;
                if (degree[v] == 1)
                    break;
            }
            if (n != 14)
                throw std::runtime_error("component not of order 14");
            for (int j = 0, i = k; j < 8; ++j)
                if (!(seen & (1 << j)))
                    order[i++] = j;
            do {
                int perm[256]{};
                for (int j = 0; j < 8; ++j)
                    perm[1 << order[j]] = 1 << j;
                for (int j = 1; j < 256; ++j)
                    perm[j] = perm[j & (j - 1)] | perm[j & -j];
                Key h{};
                for (int v : sites) {
                    int j = perm[v ^ root];
                    h[j >> 6] |= U(1) << (j & 63);
                }
                best = std::min(best, h);
            } while (std::next_permutation(order + k, order + 8));
        }
    if (roots != 16)
        throw std::runtime_error("expected 16 leaves");
    return best;
}
} // namespace shape8
