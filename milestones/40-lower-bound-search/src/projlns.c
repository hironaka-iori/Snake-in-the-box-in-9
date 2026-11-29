/* Large-neighbourhood search over contracted eight-dimensional projections.
 *
 * Reuses the exact lift evaluation of projlift.c (Round 286 lifting criterion).  One move
 * cuts a window out of the Q8 path q[0..m] and re-routes it by randomised depth-first
 * search through unused Q8 vertices (chords allowed); every completed route is scored by
 * the exact best lift, and the best route found within a node budget is proposed.
 * Windows are interior (fixed endpoints, new length in [w-LS, w+LS]) or at an end (the
 * tail is regrown freely).  Acceptance: Metropolis at temperature T on the lift length.
 * Every lift of >= REPORT edges is built in Q9 and checked pairwise before printing.
 *
 * usage: projlns -s SEED -t SECONDS -T TEMP -r REPORT -w MAXWIN -b BUDGET -i INIT -o OUT
 */
#define main projlift_main
#include "projlift.c"
#undef main
#ifndef LNS_EVAL
#define LNS_EVAL() eval(0)
#define LNS_BAD(L) ((L) < 0)
#endif

static int W = 24, BUDGET = 20000, LS = 4;
static int seg[MAXM + 2], bestseg[MAXM + 2], bestlen, bestval;
static long nodes;
static int A, Bi, tailmode, mlo, mhi; /* window: keep p[0..A], p[Bi..m] */
static int keep[MAXM + 2], nkeep;     /* p[Bi..m] saved */

/* path currently p[0..A] + seg[0..d-1] (+ keep) ; we materialise into p for evaluation */
static int materialise(int d) {
  int n = A;
  for (int k = 0; k < d; k++) p[++n] = seg[k];
  if (!tailmode) for (int k = 0; k < nkeep; k++) p[++n] = keep[k];
  m = n;
  return n;
}
static void score(int d) {
  materialise(d);
  for (int i = A + 1; i <= m; i++) pos[p[i]] = i;   /* eval needs true indices */
  int L = LNS_EVAL();
  for (int k = 0; k < d; k++) pos[seg[k]] = 1000 + k; /* back to DFS markers */
  /* tiny random tie-break so equal routes vary */
  if (L > bestval || (L == bestval && (rnd() & 3) == 0)) {
    bestval = L; bestlen = d; memcpy(bestseg, seg, sizeof(int) * d);
  }
}
static void dfs(int v, int d) {
  if (++nodes > BUDGET) return;
  if (!tailmode) {
    int tgt = keep[0];
    int x = v ^ tgt;
    if (d + 1 >= mlo && d + 1 <= mhi && x && !(x & (x - 1))) {
      /* seg ends at v, next is tgt: d interior vertices */
      score(d);
    }
    if (d >= mhi) return;
  } else {
    if (d > 0) score(d);
    if (A + d >= MAXM - 1 || d >= mhi) return;
  }
  int bs[8];
  for (int b = 0; b < 8; b++) bs[b] = b;
  for (int b = 7; b > 0; b--) { int j = rnd() % (b + 1); int t = bs[b]; bs[b] = bs[j]; bs[j] = t; }
  for (int k = 0; k < 8; k++) {
    int u = v ^ (1 << bs[k]);
    if (pos[u] >= 0) continue;
    pos[u] = 1000 + d; seg[d] = u;
    dfs(u, d + 1);
    pos[u] = -1;
    if (nodes > BUDGET) return;
  }
}

static int lnsmove(void) {
  if (rnd() & 1) reverse_all();
  int w = 4 + rnd() % (W - 3);
  tailmode = (rnd() % 4 == 0) || m < w + 2;
  if (tailmode) {
    A = m - w; if (A < 0) A = 0;
    Bi = m + 1; nkeep = 0;
    mlo = 1; mhi = w + 2 * LS;
  } else {
    A = rnd() % (m - w); Bi = A + w;
    nkeep = m - Bi + 1;
    for (int k = 0; k < nkeep; k++) keep[k] = p[Bi + k];
    int old = w - 1;
    mlo = old - LS < 1 ? 1 : old - LS; mhi = old + LS;
  }
  for (int i = A + 1; i < Bi && i <= m; i++) pos[p[i]] = -1;
  /* keep part stays marked in pos (indices fixed later) */
  bestval = -2; bestlen = -1; nodes = 0;
  int savedm = m;
  dfs(p[A], 0);
  if (bestlen < 0) { m = savedm; return 0; }
  memcpy(seg, bestseg, sizeof(int) * bestlen);
  materialise(bestlen);
  for (int i = 0; i < 256; i++) pos[i] = -1;
  for (int i = 0; i <= m; i++) pos[p[i]] = i;
  return 1;
}

int main(int argc, char **argv) {
  uint64_t seed = 1; double tl = 60, T = 0.5; int rep = 192; const char *init = NULL, *outf = "projlns.out";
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
  rs = seed * 0x9E3779B97F4A7C15ULL + 12345; for (int i = 0; i < 10; i++) rnd();
  for (int i = 0; i < 256; i++) pos[i] = -1;
  m = 0; p[0] = 0; pos[0] = 0;
  if (init) {
    FILE *f = fopen(init, "r"); static char line[8192]; int nl = 0;
    while (fgets(line, sizeof line, f)) nl++;
    int pick = rnd() % nl; rewind(f);
    for (int k = 0; k <= pick; k++) if (!fgets(line, sizeof line, f)) break;
    fclose(f);
    char *s = strchr(line, ':'); s = s ? s + 1 : line; int v9[600], n9 = 0;
    char *tok = strtok(s, " \t\n");
    while (tok) { v9[n9++] = atoi(tok); tok = strtok(0, " \t\n"); }
    char *axe = getenv("AX"); int ax = axe ? atoi(axe) : (int)(rnd() % 9); m = -1;
    for (int i = 0; i < n9; i++) { int v = v9[i]; int w = (v & ((1 << ax) - 1)) | ((v >> (ax + 1)) << ax);
      if (m < 0 || p[m] != w) p[++m] = w; }
    for (int i = 0; i <= m; i++) pos[p[i]] = i;
    fprintf(stderr, "init line %d axis %d m=%d lift=%d\n", pick, ax, m, eval(0));
  }
  FILE *fo = fopen(outf, "a");
  int cur = LNS_EVAL(); if (LNS_BAD(cur)) cur = 0; int best = cur;
  clock_t t0 = clock(); long it = 0;
  while ((double)(clock() - t0) / CLOCKS_PER_SEC < tl) {
    it++;
    save();
    if (!lnsmove()) { restore(); continue; }
    int L = LNS_EVAL();
    if (LNS_BAD(L)) { restore(); continue; }
    int dE = cur - L;
    if (dE <= 0 || urand() < exp(-dE / T)) {
      cur = L;
      if (L > best) { best = L; fprintf(stderr, "it %ld best %d (m=%d)\n", it, best, m); }
      if (L >= rep) {
        int n = build9();
        if (!check9(out9, n)) fprintf(stderr, "BUILD MISMATCH L=%d n=%d\n", L, n);
        else if (n - 1 >= rep) { fprintf(fo, "BEST v=%d edges=%d m=%d it=%ld :", n, n - 1, m, it);
          for (int i = 0; i < n; i++) fprintf(fo, " %d", out9[i]); fprintf(fo, "\n"); fflush(fo); }
      }
    } else restore();
  }
  fprintf(stderr, "done it=%ld best=%d cur=%d\n", it, best, cur);
  return 0;
}
