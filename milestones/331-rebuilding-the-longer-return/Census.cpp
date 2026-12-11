#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <intrin.h>

using Mask = std::uint64_t;
constexpr int capacity = 64;
std::array<int,capacity> labels{}, path{};
std::array<Mask,capacity> neighbours{};
std::array<std::uint64_t,capacity> counts{};
std::uint64_t calls = 0, stored = 0;
int order, threshold;

int least(Mask sites) {
    unsigned long bit;
    _BitScanForward64(&bit,sites);
    return static_cast<int>(bit);
}

void extend(int tip, Mask available, int depth) {
    ++calls;
    path[depth] = tip;
    if (depth == 0 || path[0] < tip) {
        ++counts[depth];
        if (depth >= threshold) {
            ++stored;
            std::cout << 'p' << ' ' << depth;
            for (int j=0; j<=depth; ++j) std::cout << ' ' << labels[path[j]];
            std::cout << '\n';
        }
    }
    Mask next = available & neighbours[tip];
    Mask rest = available & ~neighbours[tip];
    while (next) {
        int v = least(next);
        extend(v,rest,depth+1);
        next &= next-1;
    }
}

int main() {
    if (!(std::cin >> order >> threshold) || order < 1 || order >= capacity) return 1;
    for (int i=0; i<order; ++i) std::cin >> labels[i];
    for (int i=0; i<order; ++i) {
        for (int j=0; j<order; ++j) {
            int x = labels[i]^labels[j];
            if (x && !(x & (x-1))) neighbours[i] |= Mask(1)<<j;
        }
    }
    Mask all = (Mask(1)<<order)-1;
    for (int i=0; i<order; ++i) extend(i,all ^ (Mask(1)<<i),0);
    for (int d=0; d<order; ++d) if (counts[d]) std::cout << "n " << d << ' ' << counts[d] << '\n';
    std::cout << "total " << calls << ' ' << stored << '\n';
}
