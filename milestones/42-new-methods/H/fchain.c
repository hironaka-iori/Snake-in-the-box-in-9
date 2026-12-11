// fchain.c -- exact "fibre-chain" search for snakes in Q_D x Q_L (heavy x light).
//
// A snake is described by a light word w (k moves in Q_L) and k+1 segments: segment i is an
// induced path of Q_D lying in fibre g_i (g_0 = 0, g_{i+1} = g_i ^ (1<<w_i)); the last vertex
// of segment i equals the first vertex of segment i+1 (as Q_D points).
// Constraints (exactly the snake conditions in Q_{D+L}):
//  (a) segments in the same fibre: disjoint and non-adjacent in Q_D;
//  (b) segments i,j in Q_L-adjacent fibres: P_i & P_j = {} except the junction point when |i-j|=1.
// Total vertices = sum |P_i|; edges = vertices - 1.
//
// Symmetry: Aut(Q_D) acts on all fibres at once. Segment S = first segment of maximal length
// is taken from the canonical list (start 0, coordinates introduced in order 0,1,2,...).
// Segments before S are strictly shorter, after S at most as long.
//
// Usage: fchain D L WORD V S [shard nshard] [maxsol]
//   WORD : light moves as digits, e.g. 0102010 ; "-" for the empty word
//   V    : target number of vertices (edges+1); the search looks for >= V
//   S    : position of the maximal segment (0..k), or -1 for all positions
// Output: "SOL v0 v1 ..." lines (vertex = u | f<<D), and a final "DONE ..." summary line.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef uint64_t u64;
#define MAXS 40
static int D, L, NV;
static u64 FULL, nb[64], cnb[64], LO[6], HI[6];
static int K, M, g[MAXS], V;
static int inter[MAXS][MAXS]; // segments interact (same fibre, adjacent fibre)
// state
static int placed[MAXS], st[MAXS], en[MAXS], ln[MAXS], seq[MAXS][64];
static u64 pm[MAXS], pcn[MAXS];
static int capv[MAXS];
static int order[MAXS];
static long long nodes = 0, nsol = 0, maxsol = 1;
static int SIDX, NSMAX;
static int ub[MAXS][MAXS];       // ub[depth][j]
static int ubexact[MAXS][MAXS];
static int ubseq[MAXS][MAXS][64]; // argmax path when exact
static int EXLIM = 44, LFIRST = 1, FIRSTD = 1;
static int FC[MAXS + 1];      // FC[c]: max vertices in one fibre holding c segments (valid upper bound)
static int NF, fcapF[256], nsegF[256];
static int placedF[256], unpF[256], BF[256];            // exact UB if region popcount <= EXLIM

static inline int pc(u64 x) { return __builtin_popcountll(x); }
static inline u64 nbset(u64 X) {
  u64 r = 0;
  for (int b = 0; b < D; b++) r |= ((X & LO[b]) << (1 << b)) | ((X & HI[b]) >> (1 << b));
  return r;
}
static inline u64 flood(u64 seed, u64 avail) {
  u64 r = seed & avail, p;
  do { p = r; r |= nbset(r) & avail; } while (r != p);
  return r;
}

static u64 COL1; // odd-weight vertices
// bound on the number of further vertices of an induced path whose last vertex is v,
// all further vertices lying in reach (bipartite colour alternation)
static inline int extb(u64 reach, int v) {
  int cv = __builtin_popcount(v) & 1;
  u64 c1 = reach & COL1, c0 = reach & ~COL1;
  int nnext = pc(cv ? c0 : c1), nsame = pc(cv ? c1 : c0);
  return nnext <= nsame ? 2 * nnext : 2 * nsame + 1;
}
// region of segment i given placed ones. returns 0 if impossible.
static int region(int i, u64 *R, int *a, int *b) {
  u64 core = FULL;
  for (int j = 0; j < M; j++) if (placed[j] && j != i) {
    if (g[j] == g[i]) core &= ~pcn[j];
    else if (__builtin_popcount(g[j] ^ g[i]) == 1 && j != i - 1 && j != i + 1) core &= ~pm[j];
  }
  u64 r = core; *a = -1; *b = -1;
  if (i > 0 && placed[i - 1]) { *a = en[i - 1]; r &= ~pm[i - 1]; }
  if (i < M - 1 && placed[i + 1]) { *b = st[i + 1]; r &= ~pm[i + 1]; }
  if (*a >= 0) {
    if (!((core >> *a) & 1)) return 0;
    if (*b >= 0 && *a != *b && ((pm[i + 1] >> *a) & 1)) return 0;
    r |= 1ULL << *a;
  }
  if (*b >= 0) {
    if (!((core >> *b) & 1)) return 0;
    if (*a >= 0 && *a != *b && ((pm[i - 1] >> *b) & 1)) return 0;
    r |= 1ULL << *b;
  }
  *R = r;
  return 1;
}

// ---------- path DFS (max mode) ----------
static u64 XR; static int XB, Xbest, Xcap, Xfound, Xcur[64], Xbestseq[64];
static void maxdfs(int v, u64 bl, int len) {
  Xcur[len - 1] = v;
  if (XB < 0 || v == XB) {
    if (len > Xbest) { Xbest = len; Xfound = 1; memcpy(Xbestseq, Xcur, len * sizeof(int)); }
    if (XB >= 0) return;
  }
  if (Xbest >= Xcap || len >= Xcap) return;
  if (XB >= 0 && ((bl >> XB) & 1)) return;
  u64 av = XR & ~bl;
  u64 nx = nb[v] & av;
  if (!nx) return;
  u64 reach = flood(nx, av);
  if (XB >= 0 && !((reach >> XB) & 1)) return;
  if (len + extb(reach, v) <= Xbest) return;
  while (nx) {
    int w = __builtin_ctzll(nx); nx &= nx - 1;
    maxdfs(w, bl | nb[v] | (1ULL << w), len + 1);
    if (Xbest >= Xcap) return;
  }
}
// max length of induced path in R with optional fixed start a / end b, capped at cap
// lb: only paths longer than lb count; returns 0 if none (so result 0 means max <= lb)
static int maxpath(u64 R, int a, int b, int cap, int *bseq, int lb) {
  XR = R; XB = b; Xbest = lb < 0 ? 0 : lb; Xcap = cap; Xfound = 0;
  if (Xbest >= cap) return 0;
  if (cap <= 0) return 0;
  if (a >= 0) { if ((R >> a) & 1) maxdfs(a, 1ULL << a, 1); }
  else {
    u64 s = R;
    while (s) { int v = __builtin_ctzll(s); s &= s - 1; maxdfs(v, 1ULL << v, 1); if (Xbest >= cap) break; }
  }
  if (!Xfound) return 0;
  if (bseq) memcpy(bseq, Xbestseq, Xbest * sizeof(int));
  return Xbest;
}
// exact max with length<=cap: maxdfs records len>cap paths? no: it stops extending when best>=cap,
// but a path can only reach len>cap by extension past cap; guard by not extending at len==cap.

static void search(int depth, int psum);

// ---------- candidate enumeration ----------
typedef struct { u64 R; int a, b, T, cap, i, depth, psum, ex; int cur[64];
  int nw, wsame[MAXS], wa[MAXS], wb[MAXS], wneed[MAXS], wcap[MAXS]; u64 wR[MAXS]; } Ctx;
static int LAK = 0, LAKX = 0; // lookahead (experimental, off by default: no net gain measured)
// cheap upper bound on an induced path in R (fixed start a / end b if >= 0): best over components
// of the bipartite alternation bound 2*min(n0,n1)+1
static int cheapub(u64 R, int a, int b) {
  int best = 0;
  if (a >= 0 && !((R >> a) & 1)) return 0;
  if (b >= 0 && !((R >> b) & 1)) return 0;
  u64 rest = R;
  if (a >= 0) rest = flood(1ULL << a, R); else if (b >= 0) rest = flood(1ULL << b, R);
  if (a >= 0 && b >= 0 && !((rest >> b) & 1)) return 0;
  while (rest) {
    u64 comp = flood(rest & -rest, rest); rest &= ~comp;
    int n1 = pc(comp & COL1), n0 = pc(comp & ~COL1);
    int u = n0 < n1 ? 2 * n0 + 1 : (n1 < n0 ? 2 * n1 + 1 : 2 * n0);
    if (u > best) best = u;
  }
  return best;
} static long long lakcalls = 0, lakprunes = 0;
static void place(int i, const int *s, int len) {
  placed[i] = 1; ln[i] = len; st[i] = s[0]; en[i] = s[len - 1];
  u64 m = 0, c = 0;
  for (int t = 0; t < len; t++) { m |= 1ULL << s[t]; c |= cnb[s[t]]; seq[i][t] = s[t]; }
  pm[i] = m; pcn[i] = c;
}
static void unplace(int i) { placed[i] = 0; }

static int maxpath(u64 R, int a, int b, int cap, int *bseq, int lb);
static void candfs(Ctx *C, int v, u64 bl, int len, u64 pmask) {
  if (nsol >= maxsol) return;
  C->cur[len - 1] = v;
  // lookahead: segments that interact with this one (not walk-adjacent) only lose region as it grows
  if (C->nw && LAK > 0 && len % LAK == 0) {
    u64 pcn = pmask | nbset(pmask);
    for (int x = 0; x < C->nw; x++) {
      u64 rm = C->wsame[x] ? pcn : pmask;
      if (!(C->wR[x] & rm)) continue;
      lakcalls++;
      if (LAKX) { if (maxpath(C->wR[x] & ~rm, C->wa[x], C->wb[x], C->wcap[x], NULL, C->wneed[x] - 1) == 0) { lakprunes++; return; } }
      else if (cheapub(C->wR[x] & ~rm, C->wa[x], C->wb[x]) < C->wneed[x]) { lakprunes++; return; }
    }
  }
  if ((C->b < 0 || v == C->b) && len >= C->T && (!C->ex || len == C->ex)) {
    place(C->i, C->cur, len);
    search(C->depth + 1, C->psum + len);
    unplace(C->i);
    if (C->b >= 0) return;
  } else if (C->b >= 0 && v == C->b) return;
  if (len >= C->cap || (C->ex && len >= C->ex)) return;
  if (C->b >= 0 && ((bl >> C->b) & 1)) return;
  u64 av = C->R & ~bl;
  u64 nx = nb[v] & av;
  if (!nx) return;
  u64 reach = flood(nx, av);
  if (C->b >= 0 && !((reach >> C->b) & 1)) return;
  if (len + extb(reach, v) < (C->ex ? C->ex : C->T)) return;
  while (nx) {
    int w = __builtin_ctzll(nx); nx &= nx - 1;
    candfs(C, w, bl | nb[v] | (1ULL << w), len + 1, pmask | (1ULL << w));
    if (nsol >= maxsol) return;
  }
}

static int closedseg(int j) {
  for (int t = 0; t < M; t++) if (t != j && !placed[t] && (inter[j][t] || t == j - 1 || t == j + 1)) return 0;
  return 1;
}

// Note on vertex counting: segments share the junction Q_D point but are in different fibres,
// so they are distinct Q_{D+L} vertices. Total vertices = sum ln[i]. Emit prints all of them.

static long long dcnt[MAXS]; static long long maxnodes = 0;
static void search(int depth, int psum) {
  nodes++; dcnt[depth]++;
  if (maxnodes && nodes > maxnodes) { fprintf(stderr, "maxnodes reached\n"); exit(3); }
  if (nsol >= maxsol) return;
  if (depth == M) { if (psum >= V) {
      // print all vertices of all segments
      nsol++; printf("SOL");
      for (int i = 0; i < M; i++) for (int t = 0; t < ln[i]; t++) printf(" %d", seq[i][t] | (g[i] << D));
      printf("\n"); fflush(stdout);
    }
    return; }
  // upper bounds for unplaced
  int allclosed = 1, allexact = 1;
  int justi = order[depth - 1];
  int pend[MAXS], np = 0; u64 PR[MAXS]; int PA[MAXS], PB[MAXS];
  for (int j = 0; j < M; j++) if (!placed[j]) {
    int recompute = (depth == FIRSTD) || inter[j][justi] || j == justi - 1 || j == justi + 1;
    if (!recompute) { ub[depth][j] = ub[depth - 1][j]; ubexact[depth][j] = ubexact[depth - 1][j];
      if (ubexact[depth][j]) memcpy(ubseq[depth][j], ubseq[depth - 1][j], ub[depth][j] * sizeof(int)); }
    else {
      u64 R; int a, b;
      if (!region(j, &R, &a, &b)) return;
      int c = capv[j], p = pc(R);
      ub[depth][j] = p < c ? p : c; ubexact[depth][j] = 0;
      if (p <= EXLIM || closedseg(j)) { PR[j] = R; PA[j] = a; PB[j] = b; pend[np++] = j; }
    }
  }
  // fibre-level bound: fibre f total <= fcapF[f]
  for (int f = 0; f < NF; f++) { placedF[f] = 0; unpF[f] = 0; }
  for (int j = 0; j < M; j++) { if (placed[j]) placedF[g[j]] += ln[j]; else unpF[g[j]] += ub[depth][j]; }
  int total = 0;
  for (int f = 0; f < NF; f++) { int c = fcapF[f] - placedF[f]; BF[f] = unpF[f] < c ? unpF[f] : c; if (BF[f] < 0) return; total += BF[f]; }
  if (psum + total < V) return;
  // exact bounds, smallest regions first, with threshold
  for (int x = 1; x < np; x++) { int y = pend[x], z = x; while (z > 0 && pc(PR[pend[z - 1]]) > pc(PR[y])) { pend[z] = pend[z - 1]; z--; } pend[z] = y; }
  for (int x = 0; x < np; x++) {
    int j = pend[x], f = g[j];
    int Q = V - psum - (total - BF[f]);
    int X = unpF[f] - ub[depth][j];
    if (fcapF[f] - placedF[f] < Q) return;
    int need = Q - X;
    if (need > ub[depth][j]) return;
    clock_t q0 = clock();
    int r = maxpath(PR[j], PA[j], PB[j], ub[depth][j], ubseq[depth][j], need - 1);
    double dt = (double)(clock() - q0) / CLOCKS_PER_SEC;
    if (dt > 0.05 && getenv("PROG")) fprintf(stderr, "slow maxpath %.2fs depth %d seg %d |R|=%d a=%d b=%d cap=%d lb=%d r=%d closed=%d\n", dt, depth, j, pc(PR[j]), PA[j], PB[j], ub[depth][j], need - 1, r, closedseg(j));
    if (r == 0) return;
    unpF[f] -= ub[depth][j] - r; ub[depth][j] = r; ubexact[depth][j] = 1;
    { int c = fcapF[f] - placedF[f]; int nb2 = unpF[f] < c ? unpF[f] : c; total += nb2 - BF[f]; BF[f] = nb2; }
  }
  for (int j = 0; j < M; j++) if (!placed[j]) {
    if (!closedseg(j)) allclosed = 0;
    if (!ubexact[depth][j]) allexact = 0;
  }
  if (psum + total < V) return;
  if (allclosed && allexact) {
    // independent maxima: build the solution
    for (int j = 0; j < M; j++) if (!placed[j]) {
      ln[j] = ub[depth][j]; memcpy(seq[j], ubseq[depth][j], ln[j] * sizeof(int));
    }
    nsol++; printf("SOL");
    for (int i = 0; i < M; i++) for (int t = 0; t < ln[i]; t++) printf(" %d", seq[i][t] | (g[i] << D));
    printf("\n"); fflush(stdout);
    return;
  }
  int i = order[depth];
  Ctx C; u64 R; int a, b;
  if (!region(i, &R, &a, &b)) return;
  C.R = R; C.a = a; C.b = b; C.i = i; C.depth = depth; C.psum = psum;
  C.cap = ub[depth][i];
  { int f = g[i]; int Q = V - psum - (total - BF[f]); int X = unpF[f] - ub[depth][i];
    if (fcapF[f] - placedF[f] < Q) return;
    C.T = Q - X; if (C.T < 1) C.T = 1;
    if (getenv("DBG") && depth <= atoi(getenv("DBG"))) { fprintf(stderr, "depth %d seg %d psum %d total %d Q %d X %d T %d cap %d |R| %d a %d b %d ubs:", depth, i, psum, total, Q, X, C.T, C.cap, pc(R), a, b);
      for (int j = 0; j < M; j++) if (!placed[j]) fprintf(stderr, " %d:%d%s", j, ub[depth][j], ubexact[depth][j] ? "e" : ""); fprintf(stderr, " BF:"); for (int f2 = 0; f2 < NF; f2++) fprintf(stderr, " %d", BF[f2]); fprintf(stderr, "\n"); } }
  if (C.T > C.cap) return;
  C.nw = 0;
  if (LAK > 0) for (int j = 0; j < M; j++) if (!placed[j] && j != i && inter[i][j] && j != i - 1 && j != i + 1 && ubexact[depth][j]) {
    u64 Rj; int aj, bj;
    if (!region(j, &Rj, &aj, &bj)) return;
    if (pc(Rj) > EXLIM) continue;
    int f = g[j]; int Qj = V - psum - (total - BF[f]); int Xj = unpF[f] - ub[depth][j];
    int nd = Qj - Xj;
    if (nd <= 1) continue;
    C.wR[C.nw] = Rj; C.wa[C.nw] = aj; C.wb[C.nw] = bj; C.wneed[C.nw] = nd; C.wcap[C.nw] = ub[depth][j];
    C.wsame[C.nw] = (g[j] == g[i]); C.nw++;
  }
  // longest candidates first (exact-length passes), unless LF=0
  int lf = LFIRST;
  for (int ex = lf ? C.cap : 0; lf ? ex >= C.T : ex == 0; ex = lf ? ex - 1 : -1) {
    C.ex = ex;
    if (a >= 0) candfs(&C, a, 1ULL << a, 1, 1ULL << a);
    else { u64 s = R; while (s) { int v = __builtin_ctzll(s); s &= s - 1; candfs(&C, v, 1ULL << v, 1, 1ULL << v); if (nsol >= maxsol) return; } }
    if (nsol >= maxsol) return;
  }
}

// ---------- canonical enumeration of the maximal segment ----------
static long long repidx = 0; static int shard = 0, nshard = 1; static int nlo, curlen;
static int ccur[64];
static void candS(int v, u64 path, u64 bl, int len, int maxbit) {
  ccur[len - 1] = v;
  if (len == curlen) {
    if (repidx++ % nshard == shard) {
      NSMAX = len;
      for (int j = 0; j < M; j++) capv[j] = j < SIDX ? len - 1 : len;
      place(SIDX, ccur, len);
      long long n0 = nodes; clock_t c0 = clock();
      search(1, len);
      unplace(SIDX);
      if (getenv("PROG")) { fprintf(stderr, "rep %lld len %d nodes %lld t %.2f depthcnt", repidx - 1, len, nodes - n0, (double)(clock() - c0) / CLOCKS_PER_SEC);
        for (int d = 0; d < M; d++) fprintf(stderr, " %lld", dcnt[d]); fprintf(stderr, "\n"); memset(dcnt, 0, sizeof dcnt); }
      if (nsol >= maxsol) return;
    }
  }
  for (int b = 0; b < D && b <= maxbit + 1; b++) {
    int w = v ^ (1 << b);
    if ((bl >> w) & 1) continue;
    if (len < curlen) candS(w, path | (1ULL << w), bl | nb[v] | (1ULL << w), len + 1, b > maxbit ? b : maxbit);
    if (nsol >= maxsol) return;
  }
}

static int WW = 100, WI = 10;
static void mkorder(void) {
  // contiguous walk order from SIDX: the longer side first, then the other side
  int d = 0; order[d++] = SIDX;
  int right = (M - 1 - SIDX) >= SIDX;
  if (right) { for (int j = SIDX + 1; j < M; j++) order[d++] = j; for (int j = SIDX - 1; j >= 0; j--) order[d++] = j; }
  else { for (int j = SIDX - 1; j >= 0; j--) order[d++] = j; for (int j = SIDX + 1; j < M; j++) order[d++] = j; }
  if (getenv("ORDER")) { char *p = getenv("ORDER"); for (int d = 0; d < M; d++) order[d] = (int)strtol(p, &p, 10); }
  if (getenv("PROG")) { fprintf(stderr, "order"); for (int d = 0; d < M; d++) fprintf(stderr, " %d", order[d]); fprintf(stderr, "\n"); }
}

#include <signal.h>
#include <unistd.h>
static void onalrm(int sig) { (void)sig; fprintf(stderr, "[alarm] nodes %lld depthcnt", nodes);
  for (int d = 0; d < M; d++) fprintf(stderr, " %lld", dcnt[d]); fprintf(stderr, "\n"); alarm(10); }
int main(int argc, char **argv) {
  if (getenv("PROG")) { signal(SIGALRM, onalrm); alarm(10); }
  if (argc < 6) { fprintf(stderr, "usage: fchain D L WORD V S [shard nshard] [maxsol]\n"); return 1; }
  D = atoi(argv[1]); L = atoi(argv[2]);
  const char *w = argv[3]; V = atoi(argv[4]); int Sarg = atoi(argv[5]);
  if (argc > 7) { shard = atoi(argv[6]); nshard = atoi(argv[7]); }
  if (argc > 8) maxsol = atoll(argv[8]);
  if (getenv("MAXNODES")) maxnodes = atoll(getenv("MAXNODES"));
  if (getenv("WW")) WW = atoi(getenv("WW"));
  if (getenv("WI")) WI = atoi(getenv("WI"));
  if (getenv("LF")) LFIRST = atoi(getenv("LF"));
  if (getenv("LAKX")) LAKX = atoi(getenv("LAKX"));
  if (getenv("LAK")) LAK = atoi(getenv("LAK"));
  if (getenv("EXLIM")) EXLIM = atoi(getenv("EXLIM"));
  NV = 1 << D;
  COL1 = 0; for (int v = 0; v < (1 << D); v++) if (__builtin_popcount(v) & 1) COL1 |= 1ULL << v; FULL = (NV == 64) ? ~0ULL : ((1ULL << NV) - 1);
  for (int b = 0; b < D; b++) { LO[b] = 0; for (int v = 0; v < NV; v++) if (!((v >> b) & 1)) LO[b] |= 1ULL << v; HI[b] = FULL & ~LO[b]; }
  for (int v = 0; v < NV; v++) { nb[v] = 0; for (int b = 0; b < D; b++) nb[v] |= 1ULL << (v ^ (1 << b)); cnb[v] = nb[v] | (1ULL << v); }
  K = (strcmp(w, "-") == 0) ? 0 : (int)strlen(w); M = K + 1;
  g[0] = 0; for (int i = 0; i < K; i++) g[i + 1] = g[i] ^ (1 << (w[i] - '0'));
  for (int i = 0; i < M; i++) for (int j = 0; j < M; j++)
    inter[i][j] = (i != j) && (g[i] == g[j] || __builtin_popcount(g[i] ^ g[j]) == 1);
  nlo = (V + M - 1) / M;
  // fibre caps (computed by forest6.c; c beyond the table -> trivial bound NV)
  for (int c = 0; c <= MAXS; c++) FC[c] = NV;
  { const char *t = getenv("FCAP"); static const char *def4 = "8,8,8,8,8,8", *def5 = "14,14,15,16,16,16", *def6 = "27,28,28,28,29,30,31,32";
    if (!t) t = D == 4 ? def4 : D == 5 ? def5 : D == 6 ? def6 : "";
    int c = 1; char *q; while (*t) { long x = strtol(t, &q, 10); if (q == t) break; FC[c++] = (int)x; t = q; if (*t == ',') t++; } }
  NF = 1 << L;
  for (int f = 0; f < NF; f++) nsegF[f] = 0;
  for (int i = 0; i < M; i++) nsegF[g[i]]++;
  for (int f = 0; f < NF; f++) fcapF[f] = FC[nsegF[f]];
  clock_t t0 = clock();
  if (getenv("FIXFILE")) { // pre-place segments "i v0 v1 ..." (no symmetry reduction), search the rest
    FILE *fp = fopen(getenv("FIXFILE"), "r"); char line[4096]; int nf = 0, done[MAXS] = {0};
    memset(placed, 0, sizeof placed);
    while (fgets(line, sizeof line, fp)) { char *p = line, *q; int i = (int)strtol(p, &q, 10); if (q == p) continue; p = q;
      int r[64], n = 0; while (1) { long x = strtol(p, &q, 10); if (q == p) break; r[n++] = (int)x; p = q; }
      place(i, r, n); order[nf++] = i; done[i] = 1; }
    fclose(fp);
    for (int j = 0; j < M; j++) capv[j] = FC[1] < NV ? FC[1] : NV;
    int d = nf;
    while (d < M) { int best = -1; for (int j = 0; j < M && best < 0; j++) if (!done[j] && ((j > 0 && done[j - 1]) || (j < M - 1 && done[j + 1]))) best = j;
      if (best < 0) for (int j = 0; j < M && best < 0; j++) if (!done[j]) best = j;
      order[d++] = best; done[best] = 1; }
    int ps = 0; for (int j = 0; j < M; j++) if (placed[j]) ps += ln[j];
    FIRSTD = nf; search(nf, ps);
    printf("DONE FIX D=%d L=%d word=%s V=%d fixed=%d sols=%lld nodes=%lld time=%.1f\n", D, L, w, V, nf, nsol, nodes, (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
  }
  for (int s = (Sarg < 0 ? 0 : Sarg); s <= (Sarg < 0 ? M - 1 : Sarg); s++) {
    SIDX = s; mkorder();
    memset(placed, 0, sizeof placed);
    repidx = 0;
    if (getenv("REP")) { // run only the given rep for segment S
      int r[64], n = 0; char *p = getenv("REP"), *q;
      while (1) { long x = strtol(p, &q, 10); if (q == p) break; r[n++] = (int)x; p = q; }
      for (int j = 0; j < M; j++) capv[j] = j < SIDX ? n - 1 : n;
      place(SIDX, r, n); search(1, n); unplace(SIDX); repidx = 1;
      continue;
    }
    for (curlen = 27; curlen >= nlo; curlen--) { if (curlen > NV) continue; candS(0, 1, 1, 1, -1); if (nsol >= maxsol) break; }
    if (nsol >= maxsol) break;
  }
  printf("DONE D=%d L=%d word=%s V=%d S=%d shard=%d/%d sols=%lld nodes=%lld reps=%lld lak=%lld/%lld time=%.1f\n",
         D, L, w, V, Sarg, shard, nshard, nsol, nodes, repidx, lakprunes, lakcalls, (double)(clock() - t0) / CLOCKS_PER_SEC);
  return 0;
}
