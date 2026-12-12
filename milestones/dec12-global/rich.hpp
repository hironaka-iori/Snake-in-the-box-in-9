#pragma once
namespace rich {
// Larger five-face first. At order 28 the larger five-face can be as small as 14.
vector<Face> hosts() {
    set<U> five, six;
    for (int p = 14; p <= 16; ++p)
        for (auto x : layer(0, 0, p))
            five.insert(normal(x.mask, 5));
    for (U s : five) {
        Face a = describe(s, 5);
        for (int n = 28 - popcount(s); n <= popcount(s); ++n) {
            for (auto y : layer(unsigned(s), unsigned(a.full), n)) {
                U b = s | (U(y.mask) << 32);
                if (components(b, 6) != popcount(b) - a.edges - y.score)
                    continue;
                six.insert(normal(b, 6));
            }
        }
    }
    vector<Face> out;
    for (int p = 32; p >= 28; --p)
        for (U s : six)
            if (popcount(s) == p)
                out.push_back(describe(s, 6));
    return out;
}
// Only unblocked addresses can give edges between rows.
int room(Row x) { return popcount(x.mask & ~x.blocked); }
void retain(vector<Row> &left, const vector<Row> &right, int minimum) {
    int cap[17]{};
    for (auto y : right)
        cap[room(y)] = max(cap[room(y)], y.score);
    int best[17]{};
    for (int f = 0; f <= 16; ++f)
        for (int g = 0; g <= 16; ++g)
            best[f] = max(best[f], cap[g] + min(f, g));
    auto it = remove_if(left.begin(), left.end(),
                        [&](Row x) { return x.score + best[room(x)] < minimum; });
    left.erase(it, left.end());
}
template <class Callback> void product(vector<Row> &L, vector<Row> &R, int minimum, Callback join) {
    if (L.empty() || R.empty())
        return;
    retain(L, R, minimum);
    if (L.empty())
        return;
    retain(R, L, minimum);
    if (R.empty())
        return;
    if (R.size() < 48 || L.size() < 48) {
        for (auto x : L)
            for (auto y : R)
                join(x, y);
        return;
    }
    // Right-hand candidates at score s and room f contribute at most
    // s + min(f, room(x)). Keep the last possible word for each request.
    sort(R.begin(), R.end(), [](Row x, Row y) { return x.score > y.score; });
    int m = int((R.size() + 63) / 64);
    vector<U> occ(32 * m), blocked(32 * m), enough(33 * m);
    int last[33][17]{};
    int g[33][17]{};
    for (int i = 0; i < int(R.size()); ++i) {
        auto y = R[i];
        U bit = U(1) << (i % 64);
        int w = i / 64;
        for (unsigned b = y.mask; b; b &= b - 1)
            occ[countr_zero(b) * m + w] |= bit;
        for (unsigned b = y.blocked; b; b &= b - 1)
            blocked[countr_zero(b) * m + w] |= bit;
        int f = room(y);
        enough[(y.score + f) * m + w] |= bit;
        g[y.score][f] = w + 1;
    }
    for (int need = 31; need >= 0; --need)
        for (int w = 0; w < m; ++w)
            enough[need * m + w] |= enough[(need + 1) * m + w];
    for (int s = 0; s <= 32; ++s)
        for (int f = 0; f <= 16; ++f)
            if (g[s][f])
                for (int j = 0; j <= 16; ++j) {
                    int need = s + min(f, j);
                    last[need][j] = max(last[need][j], g[s][f]);
                }
    for (int need = 31; need >= 0; --need)
        for (int j = 0; j <= 16; ++j)
            last[need][j] = max(last[need][j], last[need + 1][j]);
    for (auto x : L) {
        int need = max(0, minimum - x.score);
        if (need > 32)
            continue;
        int end = last[need][room(x)];
        const U *rows[32];
        int n = 0;
        for (unsigned b = x.blocked; b; b &= b - 1)
            rows[n++] = occ.data() + countr_zero(b) * m;
        for (unsigned b = x.mask & ~x.blocked; b; b &= b - 1)
            rows[n++] = blocked.data() + countr_zero(b) * m;
        for (int w = 0; w < end; ++w) {
            U ok = enough[need * m + w];
            for (int j = 0; j < n && ok; ++j)
                ok &= ~rows[j][w];
            for (; ok; ok &= ok - 1)
                join(x, R[w * 64 + countr_zero(ok)]);
        }
    }
}
template <class Callback> void enumerate(Face a, int n, int threshold, Callback visit) {
    int p = popcount(a.mask), r = n - p;
    if (r > p)
        return;
    // If every section has at most 28 sites, take a 28-site one with
    // the most edges. Averaging over tied facets gives these bounds.
    if (p == 28 && n == 56 && 7 * a.edges < 3 * threshold)
        return;
    if (p == 28 && n == 55 && 14 * a.edges < 13 * threshold - 378)
        return;
    // Crossing sites are unsaturated in a and have degree at most
    // one in the opposite section. Its edge count is at most r-t/2.
    if (2 * (threshold - a.edges - r) > min(popcount(a.mask & ~a.full), r))
        return;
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
            for (int j = 0; j < 5; ++j) {
                int h = pop(w & q.low[j]);
                if (h > p || n - h > p)
                    return;
            }
            if (components(w, 7) != n - e)
                return;
            visit(w, e);
        };
#ifdef RICH_REFERENCE
        ::product(L, R, threshold - a.edges, join);
#else
        if (L.size() >= R.size())
            rich::product(L, R, threshold - a.edges, join);
        else
            rich::product(R, L, threshold - a.edges, [&](Row x, Row y) { join(y, x); });
#endif
    }
}
} // namespace rich
