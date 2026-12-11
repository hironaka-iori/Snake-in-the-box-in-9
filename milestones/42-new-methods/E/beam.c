// Diversity-penalised stochastic beam search for snakes in Q_n, finished by exact endgames.
// Build: gcc -O3 -march=native -fopenmp -o beam beam.c -lm
// Usage: ./beam key=value ...  (see defaults in main)
//  n=9 W=20000 E=175 NL=2000000 K=16 lam=0 a=1 b=0 noise=0 seed=1 target=192 report=191
//  bank=bank_tr.txt out=out.txt ET=0 (0 = endgame on every beam state)
//  B0=0: initial best of each endgame DFS. B0=191 prunes every branch that cannot reach 192 from the start;
//  the reported max is then 191 unless a completion of >= 192 edges exists.
// Score of a child = a*free + b*reachbound - lam*pen + noise*N(0,1), where
//  free = #vertices neither on the path nor adjacent to it,
//  reachbound = parity bound on the component reachable from the head,
//  pen = number of K-transition windows of the prefix (canonically relabelled) that occur in the bank.
// At depth E every beam state is handed to an exact DFS (branch and bound with the same
// reach/parity bound, node limit NL). Completions of >= report edges are written as BEST lines.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <omp.h>
#include <time.h>

#define MAXV 512
#define MAXL 260
static int B0 = 0; static int n = 9, NV, W = 20000, E = 175, K = 16, target = 192, report = 191, ET = 0;
static long NL = 2000000;
static double lam = 0, A = 1, B = 0, noise = 0;
static unsigned long seed = 1;
static uint64_t zob[MAXV], zobh[MAXV];
static uint64_t *bankh; static int nbank = 0;
static FILE *fout; static const char *initf = 0; static int P = 100;

typedef struct { uint16_t p[MAXL]; int16_t len; int16_t pen; int8_t nused; uint64_t h; } State;
typedef struct { int par; int8_t d; float sc; uint64_t h; } Child;

static uint64_t sm64(uint64_t *s) { uint64_t z = (*s += 0x9e3779b97f4a7c15ULL); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL; return z ^ (z >> 31); }
static double gauss(uint64_t *s) { double u = ((sm64(s) >> 11) + 0.5) / 9007199254740992.0, v = ((sm64(s) >> 11) + 0.5) / 9007199254740992.0; return sqrt(-2 * log(u)) * cos(6.283185307179586 * v); }

// canonical hash of transitions t[0..k-1], relabelled by first occurrence
static uint64_t winhash(const int *t, int k) {
    int lab[16]; for (int i = 0; i < 16; i++) lab[i] = -1; int nl = 0; uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < k; i++) { if (lab[t[i]] < 0) lab[t[i]] = nl++; h ^= (uint64_t)(lab[t[i]] + 1); h *= 1099511628211ULL; h ^= h >> 29; }
    return h;
}
static int cmpu64(const void *a, const void *b) { uint64_t x = *(uint64_t *)a, y = *(uint64_t *)b; return x < y ? -1 : x > y; }
static int inbank(uint64_t h) { int lo = 0, hi = nbank - 1; while (lo <= hi) { int m = (lo + hi) / 2; if (bankh[m] == h) return 1; if (bankh[m] < h) lo = m + 1; else hi = m - 1; } return 0; }
static void loadbank(const char *fn) {
    FILE *f = fopen(fn, "r"); if (!f) { fprintf(stderr, "no bank %s\n", fn); return; }
    int cap = 1 << 16; bankh = malloc(sizeof(uint64_t) * cap); char line[8192];
    while (fgets(line, sizeof line, f)) {
        int t[400], m = 0; char *s = line, *e; while (1) { long v = strtol(s, &e, 10); if (e == s) break; t[m++] = v; s = e; }
        for (int dir = 0; dir < 2; dir++) {
            int u[400]; for (int i = 0; i < m; i++) u[i] = dir ? t[m - 1 - i] : t[i];
            for (int i = 0; i + K <= m; i++) { if (nbank + 2 > cap) { cap *= 2; bankh = realloc(bankh, sizeof(uint64_t) * cap); } bankh[nbank++] = winhash(u + i, K); }
        }
    }
    fclose(f); qsort(bankh, nbank, 8, cmpu64);
    int k = 0; for (int i = 0; i < nbank; i++) if (!k || bankh[i] != bankh[k - 1]) bankh[k++] = bankh[i]; nbank = k;
    fprintf(stderr, "bank windows K=%d: %d distinct\n", K, nbank);
}

static inline int popc(int x) { return __builtin_popcount(x); }

// reach/parity bound on the number of further vertices after head w,
// given nb/onp arrays that ALREADY include w.
static int reachbound(int w, const uint8_t *nb, const uint8_t *onp) {
    static __thread uint8_t seen[MAXV]; static __thread int stamp_init = 0; (void)stamp_init;
    int q[MAXV], qh = 0, qt = 0, c[2] = {0, 0}; int cw = popc(w) & 1;
    memset(seen, 0, NV);
    for (int d = 0; d < n; d++) { int u = w ^ (1 << d); if (!onp[u] && nb[u] == 1) { seen[u] = 1; q[qt++] = u; } }
    while (qh < qt) { int v = q[qh++]; c[(popc(v) & 1) == cw]++;
        for (int d = 0; d < n; d++) { int u = v ^ (1 << d); if (!seen[u] && !onp[u] && nb[u] == 0) { seen[u] = 1; q[qt++] = u; } } }
    int c0 = c[0], c1 = c[1]; // c0: opposite colour (first vertex), c1: same colour as w
    int pb = c0 > c1 ? 2 * c1 + 1 : 2 * c0;
    // a component vertex with at most one free neighbour can only be the last vertex of the path
    int dead = 0;
    for (int i = 0; i < qt; i++) { int v = q[i], fd = 0;
        for (int d = 0; d < n; d++) { int u = v ^ (1 << d); if (seen[u]) fd++; }
        int iscand = nb[v] == 1; // candidates are entered from the head directly
        if (iscand ? fd == 0 : fd <= 1) dead++; }
    int cb = qt - (dead > 1 ? dead - 1 : 0);
    return pb < cb ? pb : cb;
}

static void buildnb(const State *s, uint8_t *nb, uint8_t *onp) {
    memset(nb, 0, NV); memset(onp, 0, NV);
    for (int i = 0; i <= s->len; i++) { int v = s->p[i]; onp[v] = 1; for (int d = 0; d < n; d++) nb[v ^ (1 << d)]++; }
}

static void emit(const uint16_t *p, int len, const char *tag) {
    #pragma omp critical(out)
    { fprintf(fout, "BEST %d %s :", len, tag); for (int i = 0; i <= len; i++) fprintf(fout, " %d", p[i]); fprintf(fout, "\n"); fflush(fout); }
}

// ---------- exact endgame DFS ----------
typedef struct { uint8_t nb[MAXV], onp[MAXV]; uint16_t p[MAXL]; int len, nused; long nodes; int best; int nrec; uint16_t bp[MAXL]; } DFS;
static void dfs(DFS *S) {
    if (S->nodes++ > NL) return;
    int h = S->p[S->len];
    if (S->len > S->best) { S->best = S->len; memcpy(S->bp, S->p, sizeof(uint16_t) * (S->len + 1)); }
    if (S->len >= report && S->nrec < 20) { emit(S->p, S->len, "endgame"); S->nrec++; }
    int thr = S->best >= report ? report : S->best + 1; // need len+bound >= thr
    int ub = reachbound(h, S->nb, S->onp);
    if (S->len + ub < thr) return;
    int lim = S->nused < n ? S->nused + 1 : n;
    for (int d = 0; d < lim; d++) {
        int w = h ^ (1 << d); if (S->onp[w] || S->nb[w] != 1) continue;
        S->onp[w] = 1; for (int e = 0; e < n; e++) S->nb[w ^ (1 << e)]++;
        int ou = S->nused; if (d == S->nused) S->nused++;
        S->p[++S->len] = w;
        dfs(S);
        S->len--; S->nused = ou; S->onp[w] = 0; for (int e = 0; e < n; e++) S->nb[w ^ (1 << e)]--;
        if (S->nodes > NL) return;
    }
}

static int cmpchild(const void *a, const void *b) { float x = ((Child *)a)->sc, y = ((Child *)b)->sc; return x < y ? 1 : x > y ? -1 : 0; }

int main(int argc, char **argv) {
    const char *bankf = "bank_tr.txt", *outf = "out.txt";
    for (int i = 1; i < argc; i++) {
        char k[64]; char *eq = strchr(argv[i], '='); if (!eq) continue; int l = eq - argv[i]; memcpy(k, argv[i], l); k[l] = 0; char *v = eq + 1;
        if (!strcmp(k, "n")) n = atoi(v); else if (!strcmp(k, "W")) W = atoi(v); else if (!strcmp(k, "E")) E = atoi(v);
        else if (!strcmp(k, "NL")) NL = atol(v); else if (!strcmp(k, "K")) K = atoi(v); else if (!strcmp(k, "lam")) lam = atof(v);
        else if (!strcmp(k, "a")) A = atof(v); else if (!strcmp(k, "b")) B = atof(v); else if (!strcmp(k, "noise")) noise = atof(v);
        else if (!strcmp(k, "seed")) seed = atol(v); else if (!strcmp(k, "target")) target = atoi(v); else if (!strcmp(k, "report")) report = atoi(v);
        else if (!strcmp(k, "bank")) bankf = v; else if (!strcmp(k, "out")) outf = v; else if (!strcmp(k, "ET")) ET = atoi(v);
        else if (!strcmp(k, "init")) initf = v; else if (!strcmp(k, "P")) P = atoi(v); else if (!strcmp(k, "B0")) B0 = atoi(v);
        else { fprintf(stderr, "unknown %s\n", k); return 1; }
    }
    NV = 1 << n; fout = fopen(outf, "a");
    uint64_t rs = seed * 7919 + 17; for (int v = 0; v < NV; v++) { zob[v] = sm64(&rs); zobh[v] = sm64(&rs); }
    if (lam != 0) loadbank(bankf);
    fprintf(stderr, "n=%d W=%d E=%d NL=%ld K=%d lam=%g a=%g b=%g noise=%g seed=%lu\n", n, W, E, NL, K, lam, A, B, noise, seed);
    State *cur = malloc(sizeof(State) * W), *nxt = malloc(sizeof(State) * W);
    Child *ch = malloc(sizeof(Child) * (size_t)W * n);
    int hcap = 1; while (hcap < 4 * W * n) hcap <<= 1; uint64_t *ht = malloc(8 * hcap);
    // start: 0,1,3,7 (first three transitions are distinct; canonical labels 0,1,2)
    int nc = 1; State *s0 = &cur[0]; memset(s0, 0, sizeof(State));
    s0->p[0] = 0; s0->p[1] = 1; s0->p[2] = 3; s0->p[3] = 7; s0->len = 3; s0->nused = 3; s0->pen = 0;
    s0->h = zob[0] ^ zob[1] ^ zob[3] ^ zob[7] ^ zobh[7];
    if (initf) { // seed the beam with the first P edges of every (canonical) line of initf
        FILE *f = fopen(initf, "r"); char line[8192]; nc = 0;
        while (f && fgets(line, sizeof line, f) && nc < W) {
            State *t = &cur[nc]; memset(t, 0, sizeof(State)); int m = 0; char *q = line, *e;
            while (m <= P) { long v = strtol(q, &e, 10); if (e == q) break; t->p[m++] = v; q = e; }
            if (m <= P) continue; t->len = P; t->h = zobh[t->p[P]]; int mx = -1;
            for (int i = 0; i <= P; i++) t->h ^= zob[t->p[i]];
            for (int i = 0; i < P; i++) { int d = __builtin_ctz(t->p[i] ^ t->p[i + 1]); if (d > mx) mx = d; }
            t->nused = mx + 1; int dup = 0; for (int j = 0; j < nc; j++) if (cur[j].h == t->h) dup = 1;
            if (!dup) nc++;
        }
        if (f) fclose(f); fprintf(stderr, "seeded %d prefixes of %d edges\n", nc, P); if (nc) *s0 = cur[0];
    }
    int bestlen = 3; State best = *s0; double t0 = omp_get_wtime();
    while (nc > 0) {
        int depth = cur[0].len;
        if (E > 0 && depth >= E) break;
        int nch = nc * n;
        #pragma omp parallel
        {
            uint8_t nb[MAXV], onp[MAXV]; uint64_t rng = seed * 1000003ULL + depth * 7777ULL + omp_get_thread_num() * 31337ULL;
            #pragma omp for schedule(dynamic, 64)
            for (int i = 0; i < nc; i++) {
                State *s = &cur[i]; buildnb(s, nb, onp);
                int freec = 0; for (int v = 0; v < NV; v++) if (!onp[v] && !nb[v]) freec++;
                int h = s->p[s->len]; int lim = s->nused < n ? s->nused + 1 : n;
                int tr[MAXL]; if (lam != 0 && s->len + 1 >= K) for (int j = 0; j < K - 1; j++) { int idx = s->len - (K - 1) + j; tr[j] = __builtin_ctz(s->p[idx] ^ s->p[idx + 1]); }
                for (int d = 0; d < n; d++) {
                    Child *c = &ch[(size_t)i * n + d]; c->sc = -1e30f; c->par = i; c->d = d;
                    if (d >= lim) continue;
                    int w = h ^ (1 << d); if (onp[w] || nb[w] != 1) continue;
                    int lost = 0; for (int e = 0; e < n; e++) { int u = w ^ (1 << e); if (!onp[u] && !nb[u]) lost++; }
                    double sc = A * (freec - lost);
                    onp[w] = 1; for (int e = 0; e < n; e++) nb[w ^ (1 << e)]++;
                    int rb = reachbound(w, nb, onp);
                    onp[w] = 0; for (int e = 0; e < n; e++) nb[w ^ (1 << e)]--;
                    if (rb == 0 && s->len + 1 < bestlen) continue; // dead end that cannot matter
                    sc += B * rb;
                    int pen = s->pen;
                    if (lam != 0 && s->len + 1 >= K) { tr[K - 1] = d; if (inbank(winhash(tr, K))) pen++; }
                    sc -= lam * pen;
                    if (noise > 0) sc += noise * gauss(&rng);
                    c->sc = (float)sc; c->h = s->h ^ zobh[h] ^ zob[w] ^ zobh[w];
                }
            }
        }
        // compact valid children, sort
        int m = 0; for (int i = 0; i < nch; i++) if (ch[i].sc > -1e29f) ch[m++] = ch[i];
        if (m == 0) break;
        qsort(ch, m, sizeof(Child), cmpchild);
        memset(ht, 0, 8 * (size_t)hcap);
        int k = 0;
        for (int i = 0; i < m && k < W; i++) {
            uint64_t hh = ch[i].h | 1; size_t pos = hh & (hcap - 1); int dup = 0;
            while (ht[pos]) { if (ht[pos] == hh) { dup = 1; break; } pos = (pos + 1) & (hcap - 1); }
            if (dup) continue; ht[pos] = hh;
            State *s = &cur[ch[i].par], *t = &nxt[k++]; int h = s->p[s->len], d = ch[i].d, w = h ^ (1 << d);
            memcpy(t, s, sizeof(State)); t->p[++t->len] = w; if (d == t->nused) t->nused++; t->h = ch[i].h;
            if (lam != 0 && t->len >= K) { int tr[64]; for (int j = 0; j < K; j++) { int idx = t->len - K + j; tr[j] = __builtin_ctz(t->p[idx] ^ t->p[idx + 1]); } if (inbank(winhash(tr, K))) t->pen++; }
        }
        State *tmp = cur; cur = nxt; nxt = tmp; nc = k;
        if (cur[0].len > bestlen) { bestlen = cur[0].len; best = cur[0]; }
        if (cur[0].len % 10 == 0) {
            int pmin = 1 << 30, pmax = 0; for (int i = 0; i < nc; i++) { if (cur[i].pen < pmin) pmin = cur[i].pen; if (cur[i].pen > pmax) pmax = cur[i].pen; }
            fprintf(stderr, "depth %d beam %d children %d pen[%d,%d] t=%.1fs\n", cur[0].len, nc, m, pmin, pmax, omp_get_wtime() - t0);
        }
        if (cur[0].len >= report) for (int i = 0; i < nc; i++) emit(cur[i].p, cur[i].len, "beam");
    }
    fprintf(stderr, "beam best %d (t=%.1fs)\n", bestlen, omp_get_wtime() - t0);
    if (E > 0 && nc > 0 && cur[0].len >= E) {
        int ne = ET > 0 && ET < nc ? ET : nc; // ET<0: all states, with per-state log lines
        long hist[MAXL] = {0}; int solved = 0, gbest = 0; long totnodes = 0;
        #pragma omp parallel for schedule(dynamic, 1) reduction(+:solved,totnodes)
        for (int i = 0; i < ne; i++) {
            DFS *S = malloc(sizeof(DFS)); State *s = &cur[i];
            buildnb(s, S->nb, S->onp); memcpy(S->p, s->p, sizeof(uint16_t) * (s->len + 1)); S->len = s->len; S->nused = s->nused;
            S->nodes = 0; S->best = B0; S->nrec = 0;
            dfs(S);
            int ok = S->nodes <= NL; solved += ok; totnodes += S->nodes;
            #pragma omp critical(h)
            { hist[S->best]++; if (ET < 0) { fprintf(stderr, "state %d max %d nodes %ld\n", i, S->best, S->nodes); fflush(stderr); } if (S->best > gbest) { gbest = S->best; if (gbest > bestlen) { bestlen = gbest; memcpy(best.p, S->bp, sizeof(uint16_t) * (gbest + 1)); best.len = gbest; } } }
            free(S);
        }
        fprintf(stderr, "endgame on %d states: exact(within NL) %d, nodes %ld, best %d, t=%.1fs\n", ne, solved, totnodes, gbest, omp_get_wtime() - t0);
        for (int L = 0; L < MAXL; L++) if (hist[L]) fprintf(stderr, "  max %d: %ld states\n", L, hist[L]);
    }
    emit(best.p, best.len, "overall");
    printf("RESULT best=%d\n", bestlen);
    return 0;
}
