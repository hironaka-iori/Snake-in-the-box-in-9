/* Exhaustive edit neighbourhood of projections (extends Round 286).
 *
 * For every input Q9 snake and every axis, take the contracted Q8 projection and
 * enumerate every sequence of at most DEPTH edits:
 *   corner flip at an interior site, insert a square detour on an edge, remove a square
 *   detour, extend an end by one vertex, backbite at an end (both ends each time).
 * After each edit sequence, the exact best lift (projlift.c eval) is computed for every
 * interval obtained by trimming at most TRIM vertices from each end.  Any lift of
 * >= REPORT edges is built in Q9, checked pairwise and printed.  A histogram of the best
 * lift per (snake, axis) is printed at the end.
 *
 * usage: projnbr DEPTH TRIM REPORT [K N] < snakes.txt   (lines of Q9 vertex lists)
 *   With K N, only the (snake, axis) pairs whose index (line-1)*9+axis is K mod N run.
 */
#define main projlift_main
#include "projlift.c"
#undef main

static int DEPTH = 2, TRIM = 3, REPORT = 192;
static long nevals, nreport;
static int bestseen;
static int full[MAXM + 2], fm;
static int hist[400];

static void setpath(int *a, int len) {
  for (int i = 0; i < 256; i++) pos[i] = -1;
  m = len; for (int i = 0; i <= m; i++) { p[i] = a[i]; pos[p[i]] = i; }
}

static void score_trims(void) {
  /* current p[0..m] is the edited path */
  fm = m; memcpy(full, p, sizeof(int) * (m + 1));
  for (int a = 0; a <= TRIM; a++)
    for (int b = 0; b <= TRIM; b++) {
      int len = fm - a - b; if (len < 1) continue;
      setpath(full + a, len);
      int L = eval(0); nevals++;
      if (L > bestseen) bestseen = L;
      if (L >= REPORT) {
        int n = build9();
        if (n - 1 == L && check9(out9, n)) {
          nreport++;
          printf("FOUND edges=%d :", n - 1);
          for (int i = 0; i < n; i++) printf(" %d", out9[i]);
          printf("\n"); fflush(stdout);
        } else fprintf(stderr, "BUILD MISMATCH %d\n", L);
      }
    }
  setpath(full, fm);
}

static int valid_simple(void) { /* p simple path in Q8 */
  for (int i = 0; i < m; i++) { int x = p[i] ^ p[i + 1]; if (!x || (x & (x - 1))) return 0; }
  return 1;
}

static void rec(int depth) {
  score_trims();
  if (depth == DEPTH) return;
  int sv[MAXM + 2], sm2 = m; memcpy(sv, p, sizeof(int) * (m + 1));
#define RESTORE() setpath(sv, sm2)
  /* corner flips */
  for (int i = 1; i < sm2; i++) {
    int a = sv[i - 1], c = sv[i + 1], x = a ^ c; if (!x || (x & (x - 1))) continue;
    int u = a ^ c ^ sv[i]; if (pos[u] >= 0) continue;
    pos[p[i]] = -1; p[i] = u; pos[u] = i;
    rec(depth + 1); RESTORE();
  }
  /* insert square detour */
  if (sm2 < MAXM - 3)
    for (int i = 0; i < sm2; i++)
      for (int b = 0; b < 8; b++) {
        int a = sv[i], c = sv[i + 1], d = 1 << b; if (d == (a ^ c)) continue;
        int u = a ^ d, w = c ^ d; if (pos[u] >= 0 || pos[w] >= 0) continue;
        for (int j = m; j > i; j--) p[j + 2] = p[j];
        p[i + 1] = u; p[i + 2] = w; m += 2; reindex(0, m);
        rec(depth + 1); RESTORE();
      }
  /* remove square detour */
  for (int i = 0; i + 3 <= sm2; i++) {
    int x = sv[i] ^ sv[i + 3]; if (!x || (x & (x - 1))) continue;
    pos[p[i + 1]] = -1; pos[p[i + 2]] = -1;
    for (int j = i + 3; j <= m; j++) p[j - 2] = p[j];
    m -= 2; reindex(0, m);
    rec(depth + 1); RESTORE();
  }
  /* end moves, both ends */
  for (int e = 0; e < 2; e++) {
    if (e) reverse_all();
    int base[MAXM + 2], bm = m; memcpy(base, p, sizeof(int) * (m + 1));
    for (int b = 0; b < 8; b++) {
      int u = base[bm] ^ (1 << b);
      if (pos[u] < 0 && bm < MAXM - 1) { p[++m] = u; pos[u] = m; rec(depth + 1); setpath(base, bm); }
      int k = pos[u];
      if (k >= 0 && k < bm - 1) {
        for (int i = k + 1, j = bm; i < j; i++, j--) { int t = p[i]; p[i] = p[j]; p[j] = t; }
        reindex(k + 1, bm); rec(depth + 1); setpath(base, bm);
      }
    }
    RESTORE();
  }
  (void)valid_simple;
}

int main(int argc, char **argv) {
  if (argc > 1) DEPTH = atoi(argv[1]);
  if (argc > 2) TRIM = atoi(argv[2]);
  if (argc > 3) REPORT = atoi(argv[3]);
  int K = 0, N = 1; if (argc > 5) { K = atoi(argv[4]); N = atoi(argv[5]); }
  static char line[16384]; int nline = 0;
  while (fgets(line, sizeof line, stdin)) {
    char *s = strchr(line, ':'); s = s ? s + 1 : line;
    int v9[600], n9 = 0; char *tok = strtok(s, " \t\n");
    while (tok) { v9[n9++] = atoi(tok); tok = strtok(0, " \t\n"); }
    if (n9 < 10) continue;
    nline++;
    for (int ax = 0; ax < 9; ax++) {
      if (((nline - 1) * 9 + ax) % N != K) continue;
      int q[MAXM + 2], qm = -1;
      for (int i = 0; i < n9; i++) { int v = v9[i]; int w = (v & ((1 << ax) - 1)) | ((v >> (ax + 1)) << ax);
        if (qm < 0 || q[qm] != w) q[++qm] = w; }
      setpath(q, qm);
      bestseen = -1;
      rec(0);
      hist[bestseen < 0 ? 0 : bestseen]++;
      fprintf(stderr, "line %d axis %d m=%d best=%d evals=%ld\n", nline, ax, qm, bestseen, nevals);
    }
  }
  printf("SUMMARY slice=%d/%d lines=%d depth=%d trim=%d evals=%ld reports>=%d: %ld\n", K, N, nline, DEPTH, TRIM, nevals, REPORT, nreport);
  for (int L = 0; L < 400; L++) if (hist[L]) printf("best %d: %d (snake,axis) pairs\n", L, hist[L]);
  return 0;
}
