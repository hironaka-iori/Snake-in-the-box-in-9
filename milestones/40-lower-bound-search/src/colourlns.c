/* Large-neighbourhood search on six-coordinate projections with four-colour lifting
 * (Round 306 criterion).
 *
 * Omit three coordinates (moved to bits 6..8).  A Q9 path x_0..x_L gives b_i = x_i & 63, a
 * sequence in Q6 whose consecutive terms are equal (a private move) or adjacent.  The parity
 * of the private bits is s_i = (i + wt(b_i) + s_0) mod 2.  Colour the private corner by its
 * antipodal pair {c, c^7}, c in 0..3.  For positions i < j:
 *   equal sites, consecutive              -> colours differ
 *   equal sites, nonconsecutive, s_i=s_j  -> differ;   s_i!=s_j -> equal
 *   adjacent sites, consecutive           -> equal
 *   adjacent sites, nonconsecutive, s_i=s_j -> differ
 * The sequence lifts to an induced Q9 path iff, after contracting equalities, there is no
 * loop and the quotient graph is 4-colourable.  Corner of colour c and parity s: c if
 * wt(c) = s mod 2, else c^7.
 *
 * Moves: cut a window and re-route it by randomised DFS over the 7 step types (6 retained
 * axes or a private stay); every completed route is scored.  Soft score
 * L - P * (loops + vertices left uncoloured by greedy DSATUR); a positive greedy count is
 * rechecked by exact backtracking (node cap).  Metropolis at T, reset to the best exact
 * sequence when the score falls more than K below it.  Every exact sequence of >= REPORT
 * edges is lifted, checked pairwise in Q9 and appended to OUT.
 *
 * usage: colourlns -s SEED -t SECONDS -T TEMP -r REPORT -w MAXWIN -b BUDGET -i INIT -o OUT
 *   env P (default 2), K (default 6), LS (default 4), CAP (exact colouring nodes, 20000).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>

#define MAXL 400
#define MAXOCC 8
static uint64_t rs = 1;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static int b[MAXL + 2], L, S0;
static int occ[64][MAXOCC + 1], cnt[64];
static int colour[MAXL + 2];
static int W = 24, BUDGET = 20000, LS = 4, P = 2, CAP = 20000;

static void reindex(void) {
  memset(cnt, 0, sizeof cnt);
  for (int i = 0; i <= L; i++) { int v = b[i]; if (cnt[v] <= MAXOCC) occ[v][cnt[v]] = i; cnt[v]++; }
}
static inline int sp(int i) { return (i + __builtin_popcount(b[i]) + S0) & 1; }

/* union-find for equalities */
static int uf[MAXL + 2];
static int find(int x) { while (uf[x] != x) { uf[x] = uf[uf[x]]; x = uf[x]; } return x; }
static int ne, ea[8 * MAXL * MAXOCC], eb[8 * MAXL * MAXOCC];

/* quotient graph */
static int nq, qid[MAXL + 2], adjn[MAXL + 2], adj[MAXL + 2][128];
static int qcol[MAXL + 2];
static long cnodes;

static int dsatur_greedy(void) { /* returns number of vertices it could not colour */
  static int satmask[MAXL + 2], done[MAXL + 2];
  for (int v = 0; v < nq; v++) { satmask[v] = 0; done[v] = 0; qcol[v] = -1; }
  int bad = 0;
  for (int k = 0; k < nq; k++) {
    int best = -1, bs = -1, bd = -1;
    for (int v = 0; v < nq; v++) if (!done[v]) {
      int s = __builtin_popcount(satmask[v]);
      if (s > bs || (s == bs && adjn[v] > bd)) { best = v; bs = s; bd = adjn[v]; }
    }
    done[best] = 1;
    int free = (~satmask[best]) & 15;
    if (!free) { bad++; continue; }
    int c = __builtin_ctz(free); qcol[best] = c;
    for (int t = 0; t < adjn[best]; t++) satmask[adj[best][t]] |= 1 << c;
  }
  return bad;
}
static int order[MAXL + 2];
static int bt(int k) {
  if (k == nq) return 1;
  if (++cnodes > CAP) return 0;
  int v = order[k], used = 0;
  for (int t = 0; t < adjn[v]; t++) { int u = adj[v][t]; if (qcol[u] >= 0) used |= 1 << qcol[u]; }
  int maxc = 4; /* symmetry: allow at most one new colour beyond those used so far */
  for (int c = 0; c < maxc; c++) if (!(used >> c & 1)) {
    qcol[v] = c; if (bt(k + 1)) return 1; qcol[v] = -1;
  }
  return 0;
}
static int exact_colour(void) {
  /* order: DSATUR-like static order by degree, BFS-connected */
  static int seen[MAXL + 2]; int no = 0;
  for (int v = 0; v < nq; v++) { seen[v] = 0; qcol[v] = -1; }
  while (no < nq) {
    int s = -1; for (int v = 0; v < nq; v++) if (!seen[v] && (s < 0 || adjn[v] > adjn[s])) s = v;
    int head = no; order[no++] = s; seen[s] = 1;
    while (head < no) { int v = order[head++];
      for (int t = 0; t < adjn[v]; t++) { int u = adj[v][t]; if (!seen[u]) { seen[u] = 1; order[no++] = u; } } }
  }
  cnodes = 0;
  return bt(0);
}

/* violations: 0 iff liftable (fills colour[]) */
static int violations(void) {
  int bad = 0;
  for (int v = 0; v < 64; v++) if (cnt[v] > MAXOCC) bad += cnt[v] - MAXOCC;
  if (bad) return bad + 1000;
  for (int i = 0; i <= L; i++) uf[i] = i;
  ne = 0;
  for (int i = 0; i < L; i++) {
    int x = b[i] ^ b[i + 1];
    if (x & (x - 1)) return 1000;
    if (!x) { ea[ne] = i; eb[ne++] = i + 1; }
    else { int r1 = find(i), r2 = find(i + 1); if (r1 != r2) uf[r1] = r2; }
  }
  for (int i = 0; i <= L; i++) {
    int v = b[i], si = sp(i);
    for (int k = 0; k < cnt[v]; k++) { int j = occ[v][k]; if (j <= i + 1) continue;
      if (sp(j) == si) { ea[ne] = i; eb[ne++] = j; }
      else { int r1 = find(i), r2 = find(j); if (r1 != r2) uf[r1] = r2; } }
    for (int a = 0; a < 6; a++) { int u = v ^ (1 << a);
      for (int k = 0; k < cnt[u]; k++) { int j = occ[u][k]; if (j <= i + 1) continue;
        if (sp(j) == si) { ea[ne] = i; eb[ne++] = j; } } }
  }
  nq = 0;
  for (int i = 0; i <= L; i++) if (find(i) == i) qid[i] = nq++;
  for (int v = 0; v < nq; v++) adjn[v] = 0;
  int loops = 0;
  for (int e = 0; e < ne; e++) {
    int x = qid[find(ea[e])], y = qid[find(eb[e])];
    if (x == y) { loops++; continue; }
    int dup = 0; for (int t = 0; t < adjn[x]; t++) if (adj[x][t] == y) { dup = 1; break; }
    if (dup) continue;
    if (adjn[x] >= 128 || adjn[y] >= 128) { loops++; continue; }
    adj[x][adjn[x]++] = y; adj[y][adjn[y]++] = x;
  }
  if (loops) return loops + dsatur_greedy();
  int g = dsatur_greedy();
  if (g && !exact_colour()) return g;
  for (int i = 0; i <= L; i++) colour[i] = qcol[qid[find(i)]];
  return 0;
}
static int softscore(void) { return L - P * violations(); }

static int out9[MAXL + 2];
static int build9(void) {
  for (int i = 0; i <= L; i++) {
    int c = colour[i], s = sp(i);
    int corner = ((__builtin_popcount(c) & 1) == s) ? c : c ^ 7;
    out9[i] = b[i] | (corner << 6);
  }
  return L + 1;
}
static int check9(int *s, int n) {
  static int idx[512]; for (int i = 0; i < 512; i++) idx[i] = -1;
  for (int i = 0; i < n; i++) { if (s[i] < 0 || s[i] > 511 || idx[s[i]] >= 0) return 0; idx[s[i]] = i; }
  for (int i = 0; i < n; i++) for (int a = 0; a < 9; a++) { int j = idx[s[i] ^ (1 << a)]; if (j >= 0 && j != i - 1 && j != i + 1) return 0; }
  for (int i = 0; i + 1 < n; i++) { int x = s[i] ^ s[i + 1]; if (!x || (x & (x - 1))) return 0; }
  return 1;
}

/* --- LNS move --- */
static int sv[MAXL + 2], svL;
static int seg[MAXL + 2], bestseg[MAXL + 2], bestlen, bestval;
static int keep[MAXL + 2], nkeep, A, tailmode, mlo, mhi;
static long nodes;
static int dcnt[64];

static void materialise(int d) {
  int n = A;
  for (int k = 0; k < d; k++) b[++n] = seg[k];
  if (!tailmode) for (int k = 0; k < nkeep; k++) b[++n] = keep[k];
  L = n;
}
static void score(int d) {
  int saveL = L; materialise(d); reindex();
  int val = softscore();
  if (val > bestval || (val == bestval && (rnd() & 3) == 0)) { bestval = val; bestlen = d; memcpy(bestseg, seg, sizeof(int) * d); }
  L = saveL;
}
static void dfs(int v, int d) {
  if (++nodes > BUDGET) return;
  if (!tailmode) {
    int x = v ^ keep[0];
    if (d + 1 >= mlo && d + 1 <= mhi && !(x & (x - 1))) score(d);
    if (d >= mhi) return;
  } else {
    if (d > 0) score(d);
    if (A + d >= MAXL - 1 || d >= mhi) return;
  }
  int bs[7]; for (int k = 0; k < 7; k++) bs[k] = k;
  for (int k = 6; k > 0; k--) { int j = rnd() % (k + 1); int t = bs[k]; bs[k] = bs[j]; bs[j] = t; }
  for (int k = 0; k < 7; k++) {
    int u = bs[k] == 6 ? v : v ^ (1 << bs[k]);
    if (dcnt[u] >= MAXOCC) continue;
    dcnt[u]++; seg[d] = u;
    dfs(u, d + 1);
    dcnt[u]--;
    if (nodes > BUDGET) return;
  }
}
static void reverse_all(void) {
  /* reversing changes position parity: keep s_i invariant by adjusting S0 */
  int sL = sp(L);
  for (int i = 0, j = L; i < j; i++, j--) { int t = b[i]; b[i] = b[j]; b[j] = t; }
  S0 = (sL + __builtin_popcount(b[0])) & 1; /* new s_0 = old s_L */
}
static int lnsmove(void) {
  if (rnd() & 1) reverse_all();
  int win = 4 + rnd() % (W - 3);
  tailmode = (rnd() % 4 == 0) || L < win + 2;
  if (tailmode) { A = L - win; if (A < 0) A = 0; nkeep = 0; mlo = 1; mhi = win + 2 * LS; }
  else {
    A = rnd() % (L - win); int Bi = A + win; nkeep = L - Bi + 1;
    for (int k = 0; k < nkeep; k++) keep[k] = b[Bi + k];
    int old = win - 1; mlo = old - LS < 1 ? 1 : old - LS; mhi = old + LS;
  }
  memset(dcnt, 0, sizeof dcnt);
  for (int i = 0; i <= A; i++) dcnt[b[i]]++;
  for (int k = 0; k < nkeep; k++) dcnt[keep[k]]++;
  bestval = -100000; bestlen = -1; nodes = 0;
  dfs(b[A], 0);
  if (bestlen < 0) return 0;
  memcpy(seg, bestseg, sizeof(int) * bestlen);
  materialise(bestlen); reindex();
  return 1;
}

int main(int argc, char **argv) {
  uint64_t seed = 1; double tl = 60, T = 0.5; int rep = 192; const char *init = NULL, *outf = "colourlns.out";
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
  if (getenv("CAP")) CAP = atoi(getenv("CAP"));
  int K = getenv("K") ? atoi(getenv("K")) : 6;
  rs = seed * 0x9E3779B97F4A7C15ULL + 12345; for (int i = 0; i < 10; i++) rnd();
  if (!init) { fprintf(stderr, "need -i\n"); return 1; }
  FILE *f = fopen(init, "r"); static char line[16384]; int nl = 0;
  while (fgets(line, sizeof line, f)) nl++;
  int pick = rnd() % nl; rewind(f);
  for (int k = 0; k <= pick; k++) if (!fgets(line, sizeof line, f)) break;
  fclose(f);
  char *s = strchr(line, ':'); s = s ? s + 1 : line; int v9[MAXL + 2], n9 = 0;
  for (char *tok = strtok(s, " \t\n,[]"); tok; tok = strtok(0, " \t\n,[]")) v9[n9++] = atoi(tok);
  /* random three omitted coordinates -> bits 6,7,8 */
  int perm[9]; for (int j = 0; j < 9; j++) perm[j] = j;
  for (int j = 8; j > 0; j--) { int k = rnd() % (j + 1); int t = perm[j]; perm[j] = perm[k]; perm[k] = t; }
  int x0 = 0;
  for (int i = 0; i < n9; i++) {
    int x = 0; for (int j = 0; j < 9; j++) if (v9[i] >> perm[j] & 1) x |= 1 << j;
    b[i] = x & 63; if (!i) x0 = x;
  }
  L = n9 - 1;
  S0 = (__builtin_popcount(x0 >> 6) + __builtin_popcount(b[0])) & 1; /* so that sp(0) = parity of private bits */
  reindex();
  int v0 = violations();
  fprintf(stderr, "init line %d L=%d omitted %d %d %d viol=%d\n", pick, L, perm[6], perm[7], perm[8], v0);
  if (v0) return 1;
  { int n = build9(); fprintf(stderr, "init lift check %d\n", check9(out9, n)); }
  FILE *fo = fopen(outf, "a");
  int cur = softscore(), best = L;
  static int bw[MAXL + 2]; int bL = L, bS = S0; memcpy(bw, b, sizeof(int) * (L + 1)); long nreset = 0;
  clock_t t0 = clock(); long it = 0, acc = 0; int svS;
  while ((double)(clock() - t0) / CLOCKS_PER_SEC < tl) {
    it++;
    memcpy(sv, b, sizeof(int) * (L + 1)); svL = L; svS = S0;
    if (!lnsmove()) { memcpy(b, sv, sizeof(int) * (svL + 1)); L = svL; S0 = svS; reindex(); continue; }
    int sc = softscore(), ok = (sc == L);
    int dE = cur - sc;
    if (dE <= 0 || urand() < exp(-dE / T)) {
      cur = sc; acc++;
      if (ok && L > best) { best = L; fprintf(stderr, "it %ld best %d\n", it, best); }
      if (ok && L >= best && (L > bL || (rnd() & 1))) { bL = L; bS = S0; memcpy(bw, b, sizeof(int) * (L + 1)); }
      if (ok && L >= rep) {
        violations(); int n = build9();
        if (!check9(out9, n)) fprintf(stderr, "BUILD MISMATCH L=%d\n", L);
        else { fprintf(fo, "BEST edges=%d it=%ld :", n - 1, it); for (int i = 0; i < n; i++) fprintf(fo, " %d", out9[i]); fprintf(fo, "\n"); fflush(fo); }
      }
    } else { memcpy(b, sv, sizeof(int) * (svL + 1)); L = svL; S0 = svS; reindex(); }
    if (cur < best - K) { memcpy(b, bw, sizeof(int) * (bL + 1)); L = bL; S0 = bS; reindex(); cur = softscore(); nreset++; }
  }
  fprintf(stderr, "done it=%ld acc=%ld resets=%ld best=%d cur=%d\n", it, acc, nreset, best, cur);
  return 0;
}
