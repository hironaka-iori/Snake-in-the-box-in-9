/* Enumerate induced paths of a specified minimum length in a 68-site chamber.
   Input: the 68 seven-bit labels. Each output line gives one ordered path. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef __uint128_t mask;
static mask neighbors[68];
static int labels[68], path[68], minimum;
static uint64_t counts[68];

static void visit(int last, mask available, int edges) {
    ++counts[edges];
    path[edges] = labels[last];
    if (edges >= minimum && path[0] < path[edges]) {
        for (int j = 0; j <= edges; ++j)
            printf("%d%c", path[j], j == edges ? '\n' : ' ');
    }
    mask options = available & neighbors[last];
    available ^= options;
    while (options) {
        int v = (uint64_t)options
            ? __builtin_ctzll((uint64_t)options)
            : 64 + __builtin_ctzll((uint64_t)(options >> 64));
        options &= options - 1;
        visit(v, available, edges + 1);
    }
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    minimum = atoi(argv[1]);
    if (minimum <= 0 || minimum >= 68) return 1;
    for (int j = 0; j < 68; ++j)
        if (scanf("%d", &labels[j]) != 1 || labels[j] < 0 || labels[j] >= 128)
            return 1;
    for (int i = 0; i < 68; ++i)
        for (int j = 0; j < 68; ++j)
            if (__builtin_popcount(labels[i] ^ labels[j]) == 1)
                neighbors[i] |= (mask)1 << j;
    for (int i = 0; i < 68; ++i)
        visit(i, (((mask)1 << 68) - 1) ^ ((mask)1 << i), 0);
    for (int k = 0; k < 68 && counts[k]; ++k)
        fprintf(stderr, "%d %llu\n", k, (unsigned long long)counts[k]);
    return 0;
}
