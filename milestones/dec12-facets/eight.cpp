#define Q7_LIBRARY
#include "proof.cpp"
#include "exact.hpp"
#include "refine.hpp"
#include "../dec12-global/rich.hpp"
#include <cstdlib>

// Least-used 8th axis, with the larger half of order n >= 57.
int main(int argc, char **argv) {
    int begin = argc > 1 ? atoi(argv[1]) : 57, last = argc > 2 ? atoi(argv[2]) : 64;
    if (begin < 57 || last > 64 || begin > last)
        return 2;
    make_four();
    auto six = make_six(29);
    for (int n = begin; n <= last; ++n) {
        int cap = n == 57 ? 51 : 111 - n;
        int threshold = std::max(n - 14, 91 - cap);
        Refined test;
        test.N = 112;
        test.C = 8;
        Crossings crossing;
        Exact exact;
        exact.bind(crossing, cap);
        long long masks = 0, screened = 0, second = 0, open = 0;
        auto report = [&](int i) {
            std::cout << "Q7 " << n << " step " << i << " masks " << masks << " screened "
                      << screened << " nodes " << test.nodes << " second " << second << " crossing "
                      << crossing.tried << " final " << exact.nodes << " survivors " << open
                      << std::endl;
        };
        int i = 0;
        for (auto a : six) {
            bool ready = false;
            rich::enumerate(a, n, threshold, [&](M w, int e) {
                if (!ready) {
                    stabilize(a.mask);
                    ready = true;
                }
                ++masks;
                if (!test.admissible(w, cap))
                    return;
                test.lo = max(test.lo, 2 * (test.c - 8));
                test.hi = min({test.hi, (e + cap) / 7, 2 * (112 - test.c) / 15});
                if (test.lo > test.hi)
                    return;
                ++screened;
                test.end = test.nodes + 50000;
                if (!test.refine(~w))
                    return;
                ++second;
                if (crossing.inspect(w, 112, 8, test.lo, test.hi)) {
                    ++open;
                    if (open < 10)
                        cout << "open " << n << " " << U(w) << " " << U(w >> 64) << " " << e
                             << endl;
                }
            });
            ++i;
#ifdef PROGRESS
            if (i <= 24 || i % 200 == 0)
                report(i);
#endif
        }
        report(i);
        if (open)
            return 1;
    }
}
