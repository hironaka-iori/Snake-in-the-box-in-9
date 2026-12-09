/* Translation-symmetric large-neighbourhood search for snakes in Q9.
 *
 * Observation (bank analysis): 18 of the 131 archived 191s satisfy v[i+96] = G(v[i]) for 95 of 96
 * indices, G(x) = pi(x) ^ c a cube automorphism; i.e. they are a 190-edge G-periodic path plus one
 * asymmetric end vertex.  This program searches the periodic class directly.
 *
 * State: automorphism G (fixed for the run), a fundamental path p[0..m-1] with G(p[0]) adjacent
 * to p[m-1], and an interval [lo,hi] of the periodic walk W[i] = G^(i div m)(p[i mod m]),
 * 0 <= i < KT*m.  Candidate snake = W[lo..hi], E = hi-lo edges, viol = number of index pairs
 * (i<j, j != i+1) with Hamming distance <= 1.  Score = E - P*viol.
 *
 * Moves: (1) window reroute: fundamental positions a+1..b-1 are replaced by a DFS route of length
 * changed by delta in {-4,-2,0,2,4}; all KT images move together; the DFS counts added violations
 * incrementally and is cut at a cap, the least-violating route is proposed (Metropolis).
 * (2) interval end moves.  (3) free rebasing (rotation of the fundamental domain).
 * Every violation-free state with E >= REPORT-EXT is extended asymmetrically at both ends by
 * exhaustive DFS; snakes with >= REPORT edges are checked pairwise in Q9 and appended to OUT.
 *
 * usage: symlns -s SEED -t SECONDS -T TEMP -r REPORT -w MAXWIN -b BUDGET -o OUT -g "p0 .. p8 c"
 *        [-k KT] [-P pen] [-i INITFILE -l LINE -f OFFSET -m M]
 *   -c KC -R TR: the interval must have at least KC*m - TR edges (default 2, 3); KT = KC+1 is sensible.
 *   -g: G(x) = pi(x) ^ c where bit i of x goes to bit p_i.
 *   -i: start from line LINE of INITFILE (Q9 vertex list): p[i] = v[OFFSET+i], i < M.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>

#define MAXM 260
#define KTMAX 8
#define MAXN (MAXM * KTMAX)
static uint64_t rs = 1;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }
#define POP(x) __builtin_popcount(x)

static int KT = 3, KC = 2, TR = 3, P = 3, WMAX = 16, BUDGET = 4000;
static int Gp[KTMAX + 1][512], Gi[512];
static int m, p[MAXM], lo, hi;
static int oc[512], nb[512];

static inline void ins(int x) { oc[x]++; for (int b = 0; b < 9; b++) nb[x ^ (1 << b)]++; }
static inline void del(int x) { oc[x]--; for (int b = 0; b < 9; b++) nb[x ^ (1 << b)]--; }

/* candidate description */
static int ca, cn, cm, clo, chi;            /* window after a, new interior length, new m, new interval */
static int cd;                              /* delta */
static int seg[MAXM], bestseg[MAXM];
static inline int fund(int r) { return r <= ca ? p[r] : (r > ca + cn ? p[r - cd] : seg[r - ca - 1]); }
static inline int inwin(int r) { return r > ca && r <= ca + cn; }

/* build base multiset (interval minus window images); returns base violations */
static int build_base(void) {
  memset(oc, 0, sizeof oc); memset(nb, 0, sizeof nb);
  int bv = 0;
  for (int idx = clo; idx <= chi; idx++) {
    int r = idx % cm, q = idx / cm;
    if (inwin(r)) continue;
    int x = Gp[q][fund(r)];
    int pred = (idx > clo) && !inwin((idx - 1) % cm);
    bv += oc[x] + nb[x] - pred;
    ins(x);
  }
  return bv;
}
static long nodes; static int cap, bestadd, nbest, tb;
static int oldseg[MAXM], oldn;
static void dfs(int u, int k, int acc) {
  if (cn == 0) { bestadd = 0; nbest = 1; return; }
  if (++nodes > BUDGET) return;
  int rr = ca + 1 + k, last = (k == cn - 1);
  int bs[9]; for (int b = 0; b < 9; b++) bs[b] = b;
  for (int b = 8; b > 0; b--) { int j = rnd() % (b + 1); int t = bs[b]; bs[b] = bs[j]; bs[j] = t; }
  for (int t = 0; t < 9; t++) {
    int w = u ^ (1 << bs[t]);
    int d = POP(w ^ tb);
    if (last) { if (d != 1) continue; } else if (d > cn - k || d == 0) continue;
    int add = 0, ni = 0, xs[KTMAX];
    for (int q = 0; q < KT; q++) {
      int idx = q * cm + rr; if (idx < clo || idx > chi) continue;
      int x = Gp[q][w];
      add += oc[x] + nb[x] - (idx > clo) - (last && idx < chi);
      ins(x); xs[ni++] = x;
      if (acc + add > cap) break;
    }
    if (acc + add <= cap) {
      seg[k] = w;
      if (last) {
        int a2 = acc + add;
        int same = (cd == 0 && memcmp(seg, oldseg, sizeof(int) * cn) == 0);
        if (!same) {
          if (a2 < bestadd) { bestadd = a2; nbest = 1; memcpy(bestseg, seg, sizeof(int) * cn); if (cap > a2) cap = a2; }
          else if (a2 == bestadd) { nbest++; if (rnd() % nbest == 0) memcpy(bestseg, seg, sizeof(int) * cn); }
        }
      } else dfs(w, k + 1, acc + add);
    }
    for (int i = 0; i < ni; i++) del(xs[i]);
    if (nodes > BUDGET) return;
  }
}

static int W[MAXN];
static int materialise(int *out) { int n = 0; for (int i = lo; i <= hi; i++) out[n++] = Gp[i / m][p[i % m]]; return n; }
static int full_viol(int l, int h) {
  ca = -1; cn = 0; cd = 0; cm = m; clo = l; chi = h;
  /* fund(r) with ca=-1,cn=0: r > -1 -> p[r] */
  return build_base();
}
static int check9(int *s, int n) {
  static int idx[512]; for (int i = 0; i < 512; i++) idx[i] = -1;
  for (int i = 0; i < n; i++) { if (s[i] < 0 || s[i] > 511 || idx[s[i]] >= 0) return 0; idx[s[i]] = i; }
  for (int i = 0; i < n; i++) for (int b = 0; b < 9; b++) { int j = idx[s[i] ^ (1 << b)]; if (j >= 0 && j != i - 1 && j != i + 1) return 0; }
  return 1;
}
/* exhaustive asymmetric extension of a valid snake at its tail; pos[] = index or -1 */
static int pos9[512], extbest, extseq[64], extcur[64];
static void extdfs(int u, int prev, int d, int maxd) {
  if (d > extbest) { extbest = d; memcpy(extseq, extcur, sizeof(int) * d); }
  if (d >= maxd) return;
  for (int b = 0; b < 9; b++) {
    int w = u ^ (1 << b); if (pos9[w] >= 0) continue;
    int ok = 1;
    for (int c = 0; c < 9 && ok; c++) { int y = w ^ (1 << c); if (y != u && pos9[y] >= 0) ok = 0; }
    if (!ok) continue;
    pos9[w] = 1000 + d; extcur[d] = w; extdfs(w, u, d + 1, maxd); pos9[w] = -1;
  }
}
static int extend(int *s, int n) { /* extends s in place at both ends; returns new n */
  for (int rep = 0; rep < 2; rep++) {
    for (int i = 0; i < 512; i++) pos9[i] = -1;
    for (int i = 0; i < n; i++) pos9[s[i]] = i;
    extbest = 0; extdfs(s[n - 1], n > 1 ? s[n - 2] : -1, 0, 12);
    for (int i = 0; i < extbest; i++) s[n++] = extseq[i];
    for (int i = 0, j = n - 1; i < j; i++, j--) { int t = s[i]; s[i] = s[j]; s[j] = t; }
  }
  return n;
}

static void rebase(int r) { /* r>0: rotate left (p'[i] = W[i+r]); r<0: rotate right */
  static int np[MAXM];
  if (r > 0) { for (int i = 0; i < m; i++) { int j = i + r; np[i] = Gp[j / m][p[j % m]]; } }
  else { int s = -r; for (int i = 0; i < m; i++) { int j = i - s; np[i] = j >= 0 ? p[j] : Gi[p[j + m]]; } }
  memcpy(p, np, sizeof(int) * m); lo -= r; hi -= r;
}

int main(int argc, char **argv) {
  uint64_t seed = 1; double tl = 60, T = 1.0; int rep = 192; const char *outf = "symlns.out", *init = NULL, *gs = NULL;
  int line_no = 0, off = 0, m0 = 0, K = 8, EXT = 4, verbose = 0;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "-s")) seed = strtoull(argv[++i], 0, 10);
    else if (!strcmp(argv[i], "-t")) tl = atof(argv[++i]);
    else if (!strcmp(argv[i], "-T")) T = atof(argv[++i]);
    else if (!strcmp(argv[i], "-r")) rep = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-w")) WMAX = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-b")) BUDGET = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-o")) outf = argv[++i];
    else if (!strcmp(argv[i], "-g")) gs = argv[++i];
    else if (!strcmp(argv[i], "-k")) KT = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-P")) P = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-K")) K = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-i")) init = argv[++i];
    else if (!strcmp(argv[i], "-l")) line_no = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-f")) off = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-m")) m0 = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-v")) verbose = 1;
    else if (!strcmp(argv[i], "-c")) KC = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-R")) TR = atoi(argv[++i]);
  }
  rs = seed * 0x9E3779B97F4A7C15ULL + 12345; for (int i = 0; i < 10; i++) rnd();
  if (!gs) { fprintf(stderr, "need -g\n"); return 1; }
  int pi[9], c;
  if (sscanf(gs, "%d %d %d %d %d %d %d %d %d %d", pi, pi + 1, pi + 2, pi + 3, pi + 4, pi + 5, pi + 6, pi + 7, pi + 8, &c) != 10) { fprintf(stderr, "bad -g\n"); return 1; }
  for (int x = 0; x < 512; x++) { int y = 0; for (int j = 0; j < 9; j++) if (x >> j & 1) y |= 1 << pi[j]; Gp[1][x] = y ^ c; Gp[0][x] = x; }
  for (int x = 0; x < 512; x++) Gi[Gp[1][x]] = x;
  for (int q = 2; q <= KTMAX; q++) for (int x = 0; x < 512; x++) Gp[q][x] = Gp[1][Gp[q - 1][x]];
  int ord = 1; for (;; ord++) { int id = 1; for (int x = 0; x < 512 && id; x++) if (Gp[ord > KTMAX ? KTMAX : ord][x] != x) id = 0; if (id || ord >= KTMAX) break; }

  if (init) {
    FILE *f = fopen(init, "r"); static char line[16384];
    for (int k = 0; k <= line_no; k++) if (!fgets(line, sizeof line, f)) { fprintf(stderr, "no line\n"); return 1; }
    fclose(f);
    char *s = strchr(line, ':'); s = s ? s + 1 : line; static int v9[1024]; int n9 = 0;
    for (char *tok = strtok(s, " \t\n,[]"); tok; tok = strtok(0, " \t\n,[]")) v9[n9++] = atoi(tok);
    m = m0; for (int i = 0; i < m; i++) p[i] = v9[off + i];
    lo = 0; hi = KC * m - 2;
  } else {
    int tries = 0;
    do { p[0] = rnd() % 512; } while (Gp[1][p[0]] == p[0] && ++tries < 1000);
    if (Gp[1][p[0]] == p[0]) { fprintf(stderr, "G is identity\n"); return 1; }
    int x = p[0], t = Gp[1][p[0]]; m = 1;
    while (POP(x ^ t) > 1) { int b; do b = rnd() % 9; while (!((x ^ t) >> b & 1)); x ^= 1 << b; p[m++] = x; }
    lo = 0; hi = KC * m - 2; if (hi < 1) hi = 1;
  }
  if (POP(Gp[1][p[0]] ^ p[m - 1]) != 1) { fprintf(stderr, "init: G(p0) not adjacent to p[m-1]\n"); return 1; }
  int viol = full_viol(lo, hi), cur = (hi - lo) - P * viol;
  fprintf(stderr, "init m=%d lo=%d hi=%d E=%d viol=%d ord(G)%s%d g=[%s]\n", m, lo, hi, hi - lo, viol, ord >= KTMAX ? ">=" : "=", ord, gs);
  FILE *fo = fopen(outf, "a");
  int best = -1, bestfull = -1; static int bp[MAXM]; int bm = 0, blo = 0, bhi = 0;
  long it = 0, acc = 0, nreset = 0, nvalid = 0; clock_t t0 = clock(); double tbest = 0, tbestfull = 0;
  while ((double)(clock() - t0) / CLOCKS_PER_SEC < tl) {
    it++;
    int N = KT * m, accepted = 0;
    /* rebase to a random feasible offset */
    { int len = hi - lo, maxlo = N - 1 - len; int target = maxlo > 0 ? (int)(rnd() % (maxlo + 1)) : 0; int r = lo - target;
      if (r > m) r = m; if (r < -m) r = -m; if (r) rebase(r); }
    if (rnd() % 100 < 15) {
      /* interval end move */
      int d = 1 + rnd() % 3; if (rnd() % 10 == 0) d = 1 + rnd() % 16; if (rnd() & 1) d = -d;
      int l = lo, h = hi; if (rnd() & 1) h += d; else l -= d;
      if (l < 0 || h > N - 1 || h - l < 1 || h - l < KC * m - TR) continue;
      int v2 = full_viol(l, h), sc = (h - l) - P * v2, dE = cur - sc;
      if (dE <= 0 || urand() < exp(-dE / T)) { lo = l; hi = h; viol = v2; cur = sc; accepted = 1; }
    } else {
      int n = rnd() % (WMAX + 1); if (n > m - 1) n = m - 1;
      ca = rnd() % (m - n); int b = ca + n + 1;       /* b <= m */
      static const int dl[20] = {0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, -2, -2, -2, 4, 4, -4};
      cd = dl[rnd() % 20]; cn = n + cd; if (cn < 0) continue;
      cm = m + cd; if (cm < 1 || cm >= MAXM) continue;
      tb = b < m ? p[b] : Gp[1][p[0]];
      if (cn == 0 && POP(p[ca] ^ tb) != 1) continue;
      /* remap interval */
      int e[2] = {lo, hi};
      for (int z = 0; z < 2; z++) { int q = e[z] / m, r = e[z] % m; int r2 = r <= ca ? r : (r >= b ? r + cd : (r - ca <= cn ? r : ca + cn)); e[z] = q * cm + r2; }
      clo = e[0]; chi = e[1]; if (chi > KT * cm - 1) chi = KT * cm - 1; if (chi - clo < 1 || chi - clo < KC * cm - TR) continue;
      oldn = n; memcpy(oldseg, p + ca + 1, sizeof(int) * n);
      int bv = build_base();
      int gain = (chi - clo) - (hi - lo);
      int slack = (int)(rnd() % 5) - 2; if (slack < 0) slack = 0;
      cap = viol - bv + slack + (gain > 0 ? (gain + P - 1) / P : 0);
      if (cap < 0) { /* base alone is already worse than allowed; still allow best effort */ cap = 0; }
      bestadd = 1 << 30; nbest = 0; nodes = 0;
      dfs(p[ca], 0, 0);
      if (nbest == 0) continue;
      int v2 = bv + bestadd, sc = (chi - clo) - P * v2, dE = cur - sc;
      if (dE <= 0 || urand() < exp(-dE / T)) {
        static int np[MAXM];
        memcpy(seg, bestseg, sizeof(int) * cn);
        for (int r = 0; r < cm; r++) np[r] = fund(r);
        memcpy(p, np, sizeof(int) * cm); m = cm; lo = clo; hi = chi; viol = v2; cur = sc; accepted = 1;
      }
    }
    if (!accepted) continue;
    acc++;
    if (verbose && acc % 2000 == 0) { int v3 = full_viol(lo, hi); fprintf(stderr, "it %ld m=%d E=%d viol=%d (recount %d) best=%d\n", it, m, hi - lo, viol, v3, best); }
    if (viol == 0) {
      int E = hi - lo; nvalid++;
      if (E > best || (E == best && (rnd() & 1))) {
        if (E > best) { tbest = (double)(clock() - t0) / CLOCKS_PER_SEC; fprintf(stderr, "t %.1f it %ld best %d m=%d\n", tbest, it, E, m); }
        best = E; bm = m; blo = lo; bhi = hi; memcpy(bp, p, sizeof(int) * m);
      }
      if (E >= rep - EXT) {
        int n = materialise(W);
        if (!check9(W, n)) { fprintf(stderr, "INTERNAL MISMATCH E=%d\n", E); }
        else {
          n = extend(W, n);
          if (n - 1 > bestfull) { bestfull = n - 1; tbestfull = (double)(clock() - t0) / CLOCKS_PER_SEC; fprintf(stderr, "t %.1f full %d (sym %d, m=%d)\n", tbestfull, bestfull, E, m); }
          if (n - 1 >= rep && check9(W, n)) {
            fprintf(fo, "BEST edges=%d sym=%d m=%d it=%ld seed=%llu g=[%s] :", n - 1, E, m, it, (unsigned long long)seed, gs);
            for (int i = 0; i < n; i++) fprintf(fo, " %d", W[i]);
            fprintf(fo, "\n"); fflush(fo);
          }
        }
      }
    }
    if (best >= 0 && cur < best - K) { m = bm; lo = blo; hi = bhi; memcpy(p, bp, sizeof(int) * m); viol = 0; cur = best; nreset++; }
  }
  fprintf(stderr, "done it=%ld acc=%ld resets=%ld valid=%ld best=%d tbest=%.1f full=%d tfull=%.1f m=%d cur=%d\n", it, acc, nreset, nvalid, best, tbest, bestfull, tbestfull, bm, cur);
  return 0;
}
