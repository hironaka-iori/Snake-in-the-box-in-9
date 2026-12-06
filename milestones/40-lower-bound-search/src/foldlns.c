/* Large-neighbourhood search in coordinate-fold space (Round 322 folding theorem).
 *
 * Fold Q9 coordinates a and 8 into one: w = (x ^ (x8 << a)) & 255, sheet s = x8, inverse
 * x = (w ^ (s << a)) | (s << 8).  A Q8 walk w[0..L] (unit steps, sites may repeat) lifts to
 * an induced Q9 path of L edges iff
 *   - no two nonconsecutive positions differ by exactly e_a;
 *   - a consecutive step outside direction a forces equal sheets;
 *   - a repeated site or a nonconsecutive ordinary neighbour forces opposite sheets;
 * and the resulting signed graph is consistent (checked by union-find with parity).
 *
 * A move cuts a window of the walk and re-routes it by randomised DFS through Q8 sites
 * (each site at most twice); every completed route is scored by the exact lift test, so
 * all sheets are re-solved globally.  Windows are interior (fixed ends, new length within
 * +-LS of the old) or at an end (tail regrown).  Metropolis on the length at temperature T.
 * Every walk of >= REPORT edges is lifted, checked pairwise in Q9 and appended to OUT.
 *
 * usage: foldlns -s SEED -t SECONDS -T TEMP -r REPORT -w MAXWIN -b BUDGET -i INIT -o OUT
 *   INIT: lines of Q9 vertex lists (optionally "...:" prefix); a random line and a random
 *   fold pair (a, b) are chosen; coordinates are permuted so that b becomes bit 8.
 *   Soft score: L - P * (violated conditions), env P (default 2); only exact lifts report.
 *   When the score falls more than K (env, default 6) below the best exact length, the walk
 *   is reset to a best exact walk (the latest of equal length is kept with probability 1/2).
 *   env A=fold direction in 0..7 after permutation (default random), env LS (default 4).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>

#define MAXL 400
static uint64_t rs = 1;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static int FA;                       /* folded direction in Q8 */
static int w[MAXL + 2], L;           /* walk w[0..L] */
static int occ[256][3], cnt[256];    /* occurrence positions of each site */
static int sheet[MAXL + 2];
static int W = 24, BUDGET = 20000, LS = 4;

static void reindex(void) {
  memset(cnt, 0, sizeof cnt);
  for (int i = 0; i <= L; i++) { int v = w[i]; if (cnt[v] < 3) occ[v][cnt[v]] = i; cnt[v]++; }
}

/* union-find with parity */
static int uf[MAXL + 2], up[MAXL + 2];
static int find(int x, int *par) { int p = 0; while (uf[x] != x) { p ^= up[x]; x = uf[x]; } *par = p; return x; }
static int unite(int x, int y, int d) { /* require s_x ^ s_y = d */
  int px, py, rx = find(x, &px), ry = find(y, &py);
  if (rx == ry) return ((px ^ py) == d);
  uf[rx] = ry; up[rx] = px ^ py ^ d; return 1;
}

/* number of violated lift conditions of w[0..L] (0 = liftable); occ/cnt must be current.
 * Union-find is greedy, so frustrated constraints are counted in scan order (an upper bound
 * on the minimum).  Fills sheet[] when the count is 0. */
static int violations(void) {
  int bad = 0;
  for (int i = 0; i <= L; i++) { uf[i] = i; up[i] = 0; }
  for (int v = 0; v < 256; v++) if (cnt[v] > 2) bad += cnt[v] - 2;
  for (int i = 0; i < L; i++) {
    int x = w[i] ^ w[i + 1];
    if (!x || (x & (x - 1))) { bad += 100; continue; }
    if (x != (1 << FA)) bad += !unite(i, i + 1, 0);
  }
  for (int i = 0; i <= L; i++) {
    int v = w[i];
    for (int k = 0; k < cnt[v] && k < 2; k++) { int j = occ[v][k]; if (j > i + 1) bad += !unite(i, j, 1); }
    for (int b = 0; b < 8; b++) {
      int u = v ^ (1 << b);
      for (int k = 0; k < cnt[u] && k < 2; k++) {
        int j = occ[u][k]; if (j <= i + 1) continue;
        if (b == FA) bad++; else bad += !unite(i, j, 1);
      }
    }
  }
  if (!bad) for (int i = 0; i <= L; i++) { int p; find(i, &p); sheet[i] = p; }
  return bad;
}
static int P = 2;
static int liftable(void) { return violations() == 0; }
static int softscore(void) { return L - P * violations(); }

static int out9[MAXL + 2];
static int build9(void) {
  for (int i = 0; i <= L; i++) out9[i] = (w[i] ^ (sheet[i] << FA)) | (sheet[i] << 8);
  return L + 1;
}
static int check9(int *s, int n) {
  static int idx[512]; for (int i = 0; i < 512; i++) idx[i] = -1;
  for (int i = 0; i < n; i++) { if (s[i] < 0 || s[i] > 511 || idx[s[i]] >= 0) return 0; idx[s[i]] = i; }
  for (int i = 0; i < n; i++) for (int b = 0; b < 9; b++) { int j = idx[s[i] ^ (1 << b)]; if (j >= 0 && j != i - 1 && j != i + 1) return 0; }
  for (int i = 0; i + 1 < n; i++) { int x = s[i] ^ s[i + 1]; if (!x || (x & (x - 1))) return 0; }
  return 1;
}

/* --- LNS move --- */
static int sv[MAXL + 2], svL;
static int seg[MAXL + 2], bestseg[MAXL + 2], bestlen, bestval;
static int keep[MAXL + 2], nkeep, A, tailmode, mlo, mhi;
static long nodes;

static int materialise(int d) {
  int n = A;
  for (int k = 0; k < d; k++) w[++n] = seg[k];
  if (!tailmode) for (int k = 0; k < nkeep; k++) w[++n] = keep[k];
  L = n; return n;
}
static void score(int d) {
  int saveL = L; materialise(d); reindex();
  int val = softscore();
  if (val > bestval || (val == bestval && (rnd() & 3) == 0)) { bestval = val; bestlen = d; memcpy(bestseg, seg, sizeof(int) * d); }
  L = saveL;
}
/* DFS occupancy uses dcnt: counts of sites in prefix w[0..A] + keep + seg so far */
static int dcnt[256];
static void dfs(int v, int d) {
  if (++nodes > BUDGET) return;
  if (!tailmode) {
    int x = v ^ keep[0];
    if (d + 1 >= mlo && d + 1 <= mhi && x && !(x & (x - 1))) score(d);
    if (d >= mhi) return;
  } else {
    if (d > 0) score(d);
    if (A + d >= MAXL - 1 || d >= mhi) return;
  }
  int bs[8]; for (int b = 0; b < 8; b++) bs[b] = b;
  for (int b = 7; b > 0; b--) { int j = rnd() % (b + 1); int t = bs[b]; bs[b] = bs[j]; bs[j] = t; }
  int prev = d >= 1 ? (d >= 2 ? seg[d - 2] : w[A]) : -1;
  for (int k = 0; k < 8; k++) {
    int u = v ^ (1 << bs[k]);
    if (dcnt[u] >= 2) continue;
    if (u == prev && bs[k] != FA) continue;     /* immediate ordinary backtrack: equal and opposite sheets */
    dcnt[u]++; seg[d] = u;
    dfs(u, d + 1);
    dcnt[u]--;
    if (nodes > BUDGET) return;
  }
}
static void reverse_all(void) { for (int i = 0, j = L; i < j; i++, j--) { int t = w[i]; w[i] = w[j]; w[j] = t; } }

static int lnsmove(void) {
  if (rnd() & 1) reverse_all();
  int win = 4 + rnd() % (W - 3);
  tailmode = (rnd() % 4 == 0) || L < win + 2;
  int Bi;
  if (tailmode) { A = L - win; if (A < 0) A = 0; Bi = L + 1; nkeep = 0; mlo = 1; mhi = win + 2 * LS; }
  else {
    A = rnd() % (L - win); Bi = A + win; nkeep = L - Bi + 1;
    for (int k = 0; k < nkeep; k++) keep[k] = w[Bi + k];
    int old = win - 1; mlo = old - LS < 1 ? 1 : old - LS; mhi = old + LS;
  }
  memset(dcnt, 0, sizeof dcnt);
  for (int i = 0; i <= A; i++) dcnt[w[i]]++;
  for (int k = 0; k < nkeep; k++) dcnt[keep[k]]++;
  bestval = -100000; bestlen = -1; nodes = 0;
  dfs(w[A], 0);
  if (bestlen < 0) return 0;
  memcpy(seg, bestseg, sizeof(int) * bestlen);
  materialise(bestlen); reindex();
  return 1;
}

int main(int argc, char **argv) {
  uint64_t seed = 1; double tl = 60, T = 0.5; int rep = 192; const char *init = NULL, *outf = "foldlns.out";
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "-s")) seed = strtoull(argv[++i], 0, 10);
    else if (!strcmp(argv[i], "-t")) tl = atof(argv[++i]);
    else if (!strcmp(argv[i], "-T")) T = atof(argv[++i]);
    else if (!strcmp(argv[i], "-r")) rep = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-w")) W = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-b")) BUDGET = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-i")) init = argv[++i];
    else if (!strcmp(argv[i], "-o")) outf = argv[++i];
  }
  if (getenv("LS")) LS = atoi(getenv("LS"));
  if (getenv("P")) P = atoi(getenv("P"));
  rs = seed * 0x9E3779B97F4A7C15ULL + 12345; for (int i = 0; i < 10; i++) rnd();
  if (!init) { fprintf(stderr, "need -i\n"); return 1; }
  FILE *f = fopen(init, "r"); static char line[16384]; int nl = 0;
  while (fgets(line, sizeof line, f)) nl++;
  int pick = rnd() % nl; rewind(f);
  for (int k = 0; k <= pick; k++) if (!fgets(line, sizeof line, f)) break;
  fclose(f);
  char *s = strchr(line, ':'); s = s ? s + 1 : line; int v9[MAXL + 2], n9 = 0;
  for (char *tok = strtok(s, " \t\n,[]"); tok; tok = strtok(0, " \t\n,[]")) v9[n9++] = atoi(tok);
  /* choose fold pair (a,b): permute coordinates so b -> 8 and a -> FA */
  int b = rnd() % 9, a; do a = rnd() % 9; while (a == b);
  int perm[9], np = 0; /* new bit j <- old bit perm[j] */
  for (int j = 0; j < 9; j++) if (j != b) perm[np++] = j;
  perm[8] = b;
  for (int j = 0; j < 8; j++) if (perm[j] == a) FA = j;
  if (getenv("A")) { int fa = atoi(getenv("A")); int t = perm[fa]; perm[fa] = perm[FA]; perm[FA] = t; FA = fa; }
  for (int i = 0; i < n9; i++) {
    int x = 0; for (int j = 0; j < 9; j++) if (v9[i] >> perm[j] & 1) x |= 1 << j;
    w[i] = (x ^ ((x >> 8 & 1) << FA)) & 255;
  }
  L = n9 - 1; reindex();
  int ok0 = liftable();
  fprintf(stderr, "init line %d L=%d fold (old %d, old %d) liftable=%d\n", pick, L, a, b, ok0);
  if (!ok0) return 1;
  FILE *fo = fopen(outf, "a");
  int cur = softscore(), best = L, K = getenv("K") ? atoi(getenv("K")) : 6;
  static int bw[MAXL + 2]; int bL = L; memcpy(bw, w, sizeof(int) * (L + 1)); long nreset = 0;
  clock_t t0 = clock(); long it = 0, acc = 0;
  while ((double)(clock() - t0) / CLOCKS_PER_SEC < tl) {
    it++;
    memcpy(sv, w, sizeof(int) * (L + 1)); svL = L;
    if (!lnsmove()) { memcpy(w, sv, sizeof(int) * (svL + 1)); L = svL; reindex(); continue; }
    int sc = softscore(), ok = (sc == L);
    int dE = cur - sc;
    if (dE <= 0 || urand() < exp(-dE / T)) {
      cur = sc; acc++;
      if (ok && L > best) { best = L; fprintf(stderr, "it %ld best %d\n", it, best); }
      if (ok && L >= best && (L > bL || (rnd() & 1))) { bL = L; memcpy(bw, w, sizeof(int) * (L + 1)); }
      if (ok && L >= rep) {
        liftable(); int n = build9();
        if (!check9(out9, n)) fprintf(stderr, "BUILD MISMATCH L=%d\n", L);
        else { fprintf(fo, "BEST edges=%d it=%ld :", n - 1, it); for (int i = 0; i < n; i++) fprintf(fo, " %d", out9[i]); fprintf(fo, "\n"); fflush(fo); }
      }
    } else { memcpy(w, sv, sizeof(int) * (svL + 1)); L = svL; reindex(); }
    if (cur < best - K) { memcpy(w, bw, sizeof(int) * (bL + 1)); L = bL; reindex(); cur = softscore(); nreset++; }
  }
  fprintf(stderr, "done it=%ld acc=%ld resets=%ld best=%d cur=%d\n", it, acc, nreset, best, cur);
  return 0;
}
