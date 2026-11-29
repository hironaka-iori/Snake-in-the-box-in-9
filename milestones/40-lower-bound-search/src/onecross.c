/* One-crossing 192 search in projection space.
 *
 * A Q9 snake that uses one coordinate exactly once projects to a Q8 path p[0..m] doubled at
 * one position c: lift m+1.  By the Round 286 criterion this is valid iff every chord (i,j)
 * of p (|i-j|>1, p[i]~p[j] in Q8) straddles c, i.e. i < c < j: the halves p[0..c] and
 * p[c..m] are each induced paths.  A 192 needs m = 191.
 *
 * This runs the projlns large-neighbourhood search with the soft score
 *   m + 1 - W * (chords not straddling the best c),
 * so the search may pass through paths with a few bad chords.  Whenever the score reaches
 * REPORT, the exact general lift (projlift eval) is built in Q9 and checked pairwise.
 * usage: as projlns, plus env W (default 2).
 */
#define LNS_EVAL() oeval()
#define LNS_BAD(L) 0
static int oeval(void);
#include "projlns.c"

static int oeval(void) {
  static int W = -1; if (W < 0) { char *e = getenv("W"); W = e ? atoi(e) : 2; }
  static int cov[MAXM + 3];
  for (int c = 0; c <= m + 1; c++) cov[c] = 0;
  int nch = 0;
  for (int i = 0; i <= m; i++)
    for (int b = 0; b < 8; b++) {
      int j = pos[p[i] ^ (1 << b)];
      if (j > i + 1) { nch++; cov[i + 1]++; cov[j]--; } /* straddles c in [i+1, j-1] */
    }
  int run = 0, best = 0;
  for (int c = 0; c <= m; c++) { run += cov[c]; if (run > best) best = run; }
  return m + 1 - W * (nch - best);
}
