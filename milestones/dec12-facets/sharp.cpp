#define Q7_LIBRARY
#include "exact.hpp"
#include "proof.cpp"
#include "refine.hpp"
#include <cstdlib>

int main(int argc, char **argv) {
    int N = argc > 1 ? atoi(argv[1]) : 114;
    int begin = argc > 2 ? atoi(argv[2]) : 57, last = argc > 3 ? atoi(argv[3]) : 64;
    int from = argc > 4 ? atoi(argv[4]) : 1, to = argc > 5 ? atoi(argv[5]) : 2161;
    if ((N != 113 && N != 114) || begin < 57 || last > 64 || begin > last || from < 1 ||
        to > 2161 || from > to)
        return 2;
    make_four();
    auto six = make_six(29);
    for (int n = begin; n <= last; ++n) {
        Refined test;
        test.N = N;
        Crossings crossing;
        Exact exact;
        long long masks = 0, open = 0, second = 0;
        int threshold = N == 114 ? (n == 57   ? 45
                                    : n == 58 ? 34
                                              : 0)
                                 : (n == 57   ? 42
                                    : n == 58 ? 37
                                    : n == 59 ? 35
                                              : 0);
        for (int i = from - 1; i < to; ++i) {
            auto a = six.at(i);
            if (2 * popcount(a.mask) < n)
                continue;
            stabilize(a.mask);
            enumerate(a, n, threshold, [&](M w, int e) {
                ++masks;
                int cap = N - n - 1;
                if (N == 113 && n == 57)
                    cap = e + 5;
                if (N == 113 && n == 58)
                    cap = 51;
                if (!test.possible(w, cap))
                    return;
                ++second;
                if (N == 113)
                    exact.bind(crossing, cap);
                if (!crossing.inspect(w, N, 13, test.lo, test.hi))
                    return;
                ++open;
                if (open <= 2000)
                    cout << "open " << n << " " << U(w) << " " << U(w >> 64) << " " << e << endl;
            });
        }
        cout << N << " sites, Q7 " << n << " hosts " << from << "-" << to << " masks " << masks
             << " nodes " << test.nodes << " crossing tests " << second << " X sets "
             << crossing.tried << " final nodes " << exact.nodes << " survivors " << open << endl;
        if (open)
            return 1;
    }
}
