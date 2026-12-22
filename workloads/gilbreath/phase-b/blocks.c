// Phase B: obstruction blocks in the Gilbreath array of halved prime gaps.
//
// Top row: a_n = (p_{n+1} - p_n) / 2 over the odd primes 3, 5, 7, ... below X.
// Row i+1 is |row_i[j] - row_i[j+1]|. Cell (i, j) depends on a_j, ..., a_{j+i}.
// The prefix of s half-gaps contains the cells with j + i <= s - 1.
//
// For each checkpoint X_c (prefix s_c = number of half-gaps with both primes < X_c):
//   H_s  largest half-gap;
//   B_s  longest maximal {0, d}-valued stretch (d >= 2) that contains a d, with row,
//        d and column (the quantity in guido-91's linear absorption theorem);
//   D_s  collapse row: first row whose entries are all <= 1;
//   N_s(k) number of windows of length k inside such a stretch that contain a d.
// For every row i < R over the full range: row maximum, longest zero run, and the
// longest {0, d} stretch for each dyadic class of d (class c: 2^(c-1) < d <= 2^c),
// which are the scales in Chase-Hunter-Tao Theorem 1.6 (iii).
//
// Independent implementation (not derived from guido-91's code). Definitions follow
// guido-91/proth-gilbreath-lean laboratorio/twoval.py and dens2.py.
//
// The half-gaps are streamed in superblocks of about 10^9 (2 GB), with warm-up and a
// right-hand margin. Shard mode assigns disjoint starting-column intervals with the same
// halos, so all row and stretch statistics can be merged exactly.
//
// The whole scan counts primes by sieving every range. A shard instead takes the total, the
// checkpoint prefixes and the count below its first range from an exact prime-counting
// formula, sieves only the ranges it buffers, and stops if formula and sieve disagree where
// both are known. It prints its owned columns [first, end) so the merge can check that the
// shards tile 0 .. half-gaps exactly.
//
// Build: gcc -O3 -march=native -fopenmp blocks.c -o blocks -lm
// Run:   ./blocks X R W checkpoint1 checkpoint2 ... > out.txt   (checkpoints ascending, <= X)
//        ./blocks --shard index count X R W checkpoint1 ... (independent column shard)
//        ./blocks --reference s R   (naive full triangle over the first s half-gaps)
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>

#define NCLS 12      // dyadic classes of d: class c holds 2^(c-1) < d <= 2^c, c = 1..11
#define LMAX 4096    // histogram cap for stretch and gap lengths
#define MAXCP 64
#define WARM 4096    // warm-up columns before each task's range
#define SBGAPS 1000000000LL  // half-gaps owned by one streamed superblock (2 GB)

typedef uint16_t cell;

static int ncp; static int64_t cpX[MAXCP], cpS[MAXCP];

static int dclass(int d) { int c = 0; while ((1 << c) < d) c++; return c; } // 2^(c-1) < d <= 2^c

// ---------- sieve: odd primes in [lo, hi) ----------
static int64_t *basep; static int nbase;
static void make_base(int64_t X) {
  int64_t r = (int64_t)sqrt((double)X) + 2;
  char *c = calloc(r + 1, 1); basep = malloc(sizeof(int64_t) * (r + 1)); nbase = 0;
  for (int64_t i = 2; i <= r; i++) if (!c[i]) { basep[nbase++] = i; for (int64_t j = i * i; j <= r; j += i) c[j] = 1; }
  free(c);
}
// Calls f(p) for every prime 3 <= p < hi, p >= lo, in order.
#define SEG (1 << 20)
static void sieve_range(int64_t lo, int64_t hi, void (*f)(void *, int64_t), void *ctx) {
  if (lo < 3) lo = 3;
  char *seg = malloc(SEG);
  for (int64_t s = lo; s < hi; s += SEG) {
    int64_t e = s + SEG < hi ? s + SEG : hi;
    memset(seg, 0, e - s);
    for (int k = 0; k < nbase; k++) {
      int64_t p = basep[k]; if (p * p >= e) break;
      int64_t st = ((s + p - 1) / p) * p; if (st < p * p) st = p * p;
      for (int64_t j = st; j < e; j += p) seg[j - s] = 1;
    }
    for (int64_t n = s; n < e; n++) if (!seg[n - s] && (n & 1)) f(ctx, n);
  }
  free(seg);
}
typedef struct { int64_t count, first, last; int64_t cpcount[MAXCP]; } CountCtx;
static void count_cb(void *v, int64_t p) {
  CountCtx *c = v; if (!c->count) c->first = p; c->last = p; c->count++;
  for (int i = 0; i < ncp; i++) if (p < cpX[i]) c->cpcount[i]++;
}

// Number of primes <= n (Lucy_Hedgehog): O(n^(3/4)) time, O(sqrt n) memory, integers only.
static int64_t prime_pi(int64_t n) {
  if (n < 2) return 0;
  int64_t r = (int64_t)sqrt((double)n);
  while (r * r > n) r--;
  while ((r + 1) * (r + 1) <= n) r++;
  int64_t *lo = malloc((r + 2) * sizeof(int64_t)), *hi = malloc((r + 2) * sizeof(int64_t));
  for (int64_t i = 1; i <= r; i++) { lo[i] = i - 1; hi[i] = n / i - 1; }  // lo[v]: count <= v; hi[i]: count <= n / i
  for (int64_t p = 2; p <= r; p++) {
    if (lo[p] == lo[p - 1]) continue;
    int64_t pc = lo[p - 1], q = p * p, end = n / q < r ? n / q : r;
    for (int64_t i = 1; i <= end; i++) { int64_t d = i * p; hi[i] -= (d <= r ? hi[d] : lo[n / d]) - pc; }
    for (int64_t i = r; i >= q; i--) lo[i] -= lo[i / p] - pc;
  }
  int64_t ans = hi[1];
  free(lo); free(hi);
#ifdef PI_FAULT_FROM  // test builds only: one prime too many from this bound on
  if (n >= PI_FAULT_FROM) ans++;
#endif
  return ans;
}
static int64_t odd_primes_below(int64_t x) { return x <= 3 ? 0 : prime_pi(x - 1) - 1; }

// Sieve ranges [r * step, (r + 1) * step) clipped to X. Ranges [wlo, whi) are counted, and
// off[r] (odd primes below range r) is known for wlo <= r <= whi.
static CountCtx *cc; static int64_t *off; static int NR, wlo, whi; static int64_t step, Xs;
#define GAPIDX(r) (off[r] > 0 ? off[r] - 1 : 0)         // first half-gap produced by range r
static int64_t range_lo(int r) { int64_t lo = r * step; return lo < Xs ? lo : Xs; }
static void count_range(int r) {
  memset(&cc[r], 0, sizeof cc[r]);
  sieve_range(range_lo(r), range_lo(r + 1), count_cb, &cc[r]);
}
static void extend_down(int r) { while (wlo > r) { wlo--; count_range(wlo); off[wlo] = off[wlo + 1] - cc[wlo].count; } }
static void extend_up(int r) { while (whi < r) { count_range(whi); off[whi + 1] = off[whi] + cc[whi].count; whi++; } }

// A shard's formula counts must agree with its own sieve wherever the sieved ranges reach.
static int check_counts(int64_t s) {
  int ok = 1;
  if (wlo == 0 && off[0] != 0) {
    fprintf(stderr, "count mismatch: sieve implies %lld odd primes below 0\n", (long long)off[0]); ok = 0;
  }
  if (whi == NR && off[NR] != s + 1) {
    fprintf(stderr, "count mismatch below X: sieve %lld, formula %lld\n", (long long)off[NR], (long long)(s + 1)); ok = 0;
  }
  int64_t lo = range_lo(wlo), hi = range_lo(whi);
  for (int c = 0; c < ncp; c++) {
    if (cpX[c] < lo || cpX[c] > hi) continue;
    int64_t n = off[wlo];
    for (int r = wlo; r < whi; r++) n += cc[r].cpcount[c];
    if (n - 1 != cpS[c]) {
      fprintf(stderr, "count mismatch below checkpoint %lld: sieve %lld, formula %lld half-gaps\n",
              (long long)cpX[c], (long long)(n - 1), (long long)cpS[c]); ok = 0;
    }
  }
  return ok;
}
typedef struct { cell *a; int64_t idx; int64_t prev; } FillCtx;
static void fill_cb(void *v, int64_t p) {
  FillCtx *c = v;
  if (c->prev) { int64_t g = (p - c->prev) / 2; if (g > 65535) { fprintf(stderr, "gap overflow\n"); exit(1); } c->a[c->idx++] = (cell)g; }
  c->prev = p;
}

// ---------- statistics ----------
typedef struct {
  // per row
  int *rowMax; int64_t *rowMaxCol;
  int *zeroMax; int64_t *zeroMaxCol;
  int *blkMax; int *blkMaxD; int64_t *blkMaxCol;   // [row * NCLS + cls]
  int64_t *firstBig;                               // first column with entry >= 2, per row
  // per checkpoint
  int Btr[MAXCP], Bfull[MAXCP]; int BtrRow[MAXCP], BfullRow[MAXCP], BtrD[MAXCP], BfullD[MAXCP];
  int64_t BtrCol[MAXCP], BfullCol[MAXCP];
  // window histograms: stretch lengths and inner zero gaps, per minimal checkpoint and class
  int64_t *HL, *HG;                                // [(cp * NCLS + cls) * LMAX + len]
} Stats;

static void stats_init(Stats *st, int R) {
  memset(st, 0, sizeof *st);
  st->rowMax = calloc(R, sizeof(int)); st->rowMaxCol = calloc(R, sizeof(int64_t));
  st->zeroMax = calloc(R, sizeof(int)); st->zeroMaxCol = calloc(R, sizeof(int64_t));
  st->blkMax = calloc((size_t)R * NCLS, sizeof(int)); st->blkMaxD = calloc((size_t)R * NCLS, sizeof(int));
  st->blkMaxCol = calloc((size_t)R * NCLS, sizeof(int64_t));
  st->firstBig = malloc(R * sizeof(int64_t)); for (int i = 0; i < R; i++) st->firstBig[i] = INT64_MAX;
  st->HL = calloc((size_t)MAXCP * NCLS * LMAX, sizeof(int64_t));
  st->HG = calloc((size_t)MAXCP * NCLS * LMAX, sizeof(int64_t));
}

// minimal checkpoint containing a cell at (row k, column f)
static int min_cp(int64_t f, int k) {
  for (int c = 0; c < ncp; c++) if (f + k <= cpS[c] - 1) return c;
  return -1;
}

typedef struct {
  int64_t lastNZ;     // column of last nonzero entry
  int curV;           // value of current group (0: none)
  int64_t lo, f;      // stretch start, first d
  int counted, cp, hcp; // counted stretch; initial checkpoint and current histogram bin
} RowState;

static inline void hist_add(int64_t *H, int cp, int cls, int64_t len) {
  if (cp < 0 || len <= 0) return;
  if (len >= LMAX) len = LMAX - 1;
  H[((size_t)cp * NCLS + cls) * LMAX + len]++;
}

static inline void hist_update(int64_t *H, int cp, int cls, int64_t len, int delta) {
  if (cp < 0 || cp >= ncp || len <= 0) return;
  if (len >= LMAX) len = LMAX - 1;
  H[((size_t)cp * NCLS + cls) * LMAX + len] += delta;
}

static void advance_group_prefixes(Stats *st, RowState *rs, int k, int64_t reach) {
  if (rs->curV < 2 || !rs->counted) return;
  int cls = dclass(rs->curV);
  while (rs->hcp >= 0) {
    int64_t lim = cpS[rs->hcp] - 1 - k;
    if (lim >= reach) break;
    int64_t length = lim - rs->lo + 1;
    int64_t trailing_zeros = lim - rs->lastNZ;
    hist_update(st->HL, rs->hcp, cls, length, 1);
    hist_update(st->HG, rs->hcp, cls, trailing_zeros, 1);
    hist_update(st->HL, rs->hcp + 1, cls, length, -1);
    hist_update(st->HG, rs->hcp + 1, cls, trailing_zeros, -1);
    rs->hcp = rs->hcp + 1 < ncp ? rs->hcp + 1 : -1;
  }
}

static int witness_precedes(int row, int d, int64_t col, int old_row, int old_d, int64_t old_col) {
  if (row != old_row) return row < old_row;
  if (d != old_d) return d < old_d;
  return col < old_col;
}

static void close_group(Stats *st, RowState *rs, int k, int64_t hi, int64_t endGap) {
  if (rs->curV < 2 || !rs->counted) return;
  advance_group_prefixes(st, rs, k, hi);
  int d = rs->curV, cls = dclass(d);
  int64_t L = hi - rs->lo + 1;
  hist_add(st->HG, rs->hcp, cls, endGap);
  hist_add(st->HL, rs->hcp, cls, L);
  int bi = k * NCLS + cls;
  if (L > st->blkMax[bi] || (L == st->blkMax[bi] && L > 0 &&
      witness_precedes(k, d, rs->lo, k, st->blkMaxD[bi], st->blkMaxCol[bi]))) {
    st->blkMax[bi] = (int)L; st->blkMaxD[bi] = d; st->blkMaxCol[bi] = rs->lo;
  }
  int c = rs->cp; if (c < 0) return;
  // truncation by checkpoint c (and later ones, if the stretch straddles them)
  for (; c < ncp; c++) {
    int64_t lim = cpS[c] - 1 - k;
    if (lim >= hi) {
      if (L > st->Bfull[c] || (L == st->Bfull[c] && L > 0 &&
          witness_precedes(k, d, rs->lo, st->BfullRow[c], st->BfullD[c], st->BfullCol[c]))) {
        st->Bfull[c] = (int)L; st->BfullRow[c] = k; st->BfullD[c] = d; st->BfullCol[c] = rs->lo;
      }
      break;
    }
    int64_t Lt = lim - rs->lo + 1;
    if (Lt > st->Btr[c] || (Lt == st->Btr[c] && Lt > 0 &&
        witness_precedes(k, d, rs->lo, st->BtrRow[c], st->BtrD[c], st->BtrCol[c]))) {
      st->Btr[c] = (int)Lt; st->BtrRow[c] = k; st->BtrD[c] = d; st->BtrCol[c] = rs->lo;
    }
  }
}

// Scan columns [j0, j1) (global indices) of row k, values v[j - base].
static void scan_row(Stats *st, RowState *rs, int k, const cell *v, int64_t base,
                     int64_t j0, int64_t j1, int64_t c0, int64_t c1) {
  for (int64_t j = j0; j < j1; j++) {
    int x = v[j - base];
    if (j >= c0 && j < c1) {
      if (x > st->rowMax[k] || (x == st->rowMax[k] && j < st->rowMaxCol[k])) {
        st->rowMax[k] = x; st->rowMaxCol[k] = j;
      }
      if (x >= 2 && j < st->firstBig[k]) st->firstBig[k] = j;
    }
    if (x == 0) continue;
    int64_t z = j - rs->lastNZ - 1;               // zero run just ended, starting at lastNZ + 1
    int64_t zs = rs->lastNZ + 1;
    if (z > 0 && zs >= c0 && zs < c1 &&
        (z > st->zeroMax[k] || (z == st->zeroMax[k] && zs < st->zeroMaxCol[k]))) {
      st->zeroMax[k] = (int)z; st->zeroMaxCol[k] = zs;
    }
    if (x == rs->curV) {
      if (rs->counted) {
        advance_group_prefixes(st, rs, k, j);
        hist_add(st->HG, rs->hcp, dclass(x), z);
      }
    } else {
      close_group(st, rs, k, j - 1, z);
      rs->curV = x; rs->lo = rs->lastNZ + 1; rs->f = j;
      rs->counted = (x >= 2 && rs->lo >= c0 && rs->lo < c1);
      rs->cp = rs->counted ? min_cp(j, k) : -1;
      rs->hcp = rs->cp;
      if (rs->counted) hist_add(st->HG, rs->hcp, dclass(x), z);
    }
    rs->lastNZ = j;
  }
}

// Close everything at the end of row k's data (last column `last`).
static void finish_row(Stats *st, RowState *rs, int k, int64_t last, int64_t c0, int64_t c1) {
  int64_t z = last - rs->lastNZ;
  int64_t zs = rs->lastNZ + 1;
  if (z > 0 && zs >= c0 && zs < c1 &&
      (z > st->zeroMax[k] || (z == st->zeroMax[k] && zs < st->zeroMaxCol[k]))) {
    st->zeroMax[k] = (int)z; st->zeroMaxCol[k] = zs;
  }
  close_group(st, rs, k, last, z);
  rs->curV = 0; rs->counted = 0;
}

static int row_open(const RowState *rs, int64_t c1, int64_t cur) {
  if (rs->curV >= 2 && rs->counted) return 1;     // stretch started < c1 still open
  if (rs->lastNZ + 1 < c1 && cur > rs->lastNZ + 1) return 1;  // zero run started < c1 open
  return 0;
}

// Process task columns [c0, c1) of the half-gaps 0..s-1. The buffer a holds the half-gaps
// with global indices [abase, aend).
static void run_task(Stats *st, const cell *a, int64_t abase, int64_t aend, int64_t s, int R, int64_t W,
                     int64_t c0, int64_t c1, cell *buf, RowState *rs) {
  int64_t ws = c0 > WARM ? c0 - WARM : 0;
  if (ws < abase) { fprintf(stderr, "warm-up before buffer start\n"); exit(2); }
  for (int k = 0; k < R; k++) {
    rs[k].lastNZ = ws - 1; rs[k].curV = 0; rs[k].counted = 0;
    rs[k].cp = -1; rs[k].hcp = -1;
  }
  int done = 0;
  for (int64_t cs = ws; cs < s && !done; cs += W) {
    int64_t n = W + R; if (cs + n > s) n = s - cs;
    if (cs + n > aend) { fprintf(stderr, "task reads past buffer end at column %lld\n", (long long)(cs + n)); exit(2); }
    memcpy(buf, a + (cs - abase), n * sizeof(cell));
    int64_t len = n;                      // valid entries of the current row in buf
    for (int k = 0; k < R && len > 0; k++) {
      // columns of row k in this chunk: cs .. cs + min(W, len) - 1, and globally j + k <= s - 1
      int64_t m = len < W ? len : W;
      int64_t lastGlobal = s - 1 - k;     // last column of row k in the whole data
      int64_t j1 = cs + m; if (j1 > lastGlobal + 1) j1 = lastGlobal + 1;
      if (j1 > cs) scan_row(st, &rs[k], k, buf, cs, cs, j1, c0, c1);
      if (j1 == lastGlobal + 1 && cs + m >= lastGlobal + 1) finish_row(st, &rs[k], k, lastGlobal, c0, c1);
      for (int64_t j = 0; j + 1 < len; j++) { int x = buf[j], y = buf[j + 1]; buf[j] = (cell)(x > y ? x - y : y - x); }
      len--;
    }
    if (cs + W >= c1) {
      done = 1;
      for (int k = 0; k < R; k++) if (row_open(&rs[k], c1, cs + W) && cs + W <= s - 1 - k) { done = 0; break; }
      if (cs + W >= c1 + 65536) {
        for (int k = 0; k < R; k++) if (row_open(&rs[k], c1, cs + W) && cs + W <= s - 1 - k) {
          fprintf(stderr, "stretch longer than margin at row %d near column %lld\n", k, (long long)(cs + W));
          exit(2);
        }
      }
    }
  }
}

static void stats_merge(Stats *dst, const Stats *src, int R) {
  for (int k = 0; k < R; k++) {
    if (src->rowMax[k] > dst->rowMax[k] ||
        (src->rowMax[k] == dst->rowMax[k] && src->rowMaxCol[k] < dst->rowMaxCol[k])) {
      dst->rowMax[k] = src->rowMax[k]; dst->rowMaxCol[k] = src->rowMaxCol[k];
    }
    if (src->zeroMax[k] > dst->zeroMax[k] ||
        (src->zeroMax[k] == dst->zeroMax[k] && src->zeroMax[k] > 0 &&
         src->zeroMaxCol[k] < dst->zeroMaxCol[k])) {
      dst->zeroMax[k] = src->zeroMax[k]; dst->zeroMaxCol[k] = src->zeroMaxCol[k];
    }
    if (src->firstBig[k] < dst->firstBig[k]) dst->firstBig[k] = src->firstBig[k];
    for (int c = 0; c < NCLS; c++) {
      int i = k * NCLS + c;
      if (src->blkMax[i] > dst->blkMax[i] ||
          (src->blkMax[i] == dst->blkMax[i] && src->blkMax[i] > 0 &&
           witness_precedes(k, src->blkMaxD[i], src->blkMaxCol[i],
                            k, dst->blkMaxD[i], dst->blkMaxCol[i]))) {
        dst->blkMax[i] = src->blkMax[i]; dst->blkMaxD[i] = src->blkMaxD[i]; dst->blkMaxCol[i] = src->blkMaxCol[i];
      }
    }
  }
  for (int c = 0; c < ncp; c++) {
    if (src->Btr[c] > dst->Btr[c] ||
        (src->Btr[c] == dst->Btr[c] && src->Btr[c] > 0 &&
         witness_precedes(src->BtrRow[c], src->BtrD[c], src->BtrCol[c],
                          dst->BtrRow[c], dst->BtrD[c], dst->BtrCol[c]))) {
      dst->Btr[c] = src->Btr[c]; dst->BtrRow[c] = src->BtrRow[c]; dst->BtrD[c] = src->BtrD[c]; dst->BtrCol[c] = src->BtrCol[c];
    }
    if (src->Bfull[c] > dst->Bfull[c] ||
        (src->Bfull[c] == dst->Bfull[c] && src->Bfull[c] > 0 &&
         witness_precedes(src->BfullRow[c], src->BfullD[c], src->BfullCol[c],
                          dst->BfullRow[c], dst->BfullD[c], dst->BfullCol[c]))) {
      dst->Bfull[c] = src->Bfull[c]; dst->BfullRow[c] = src->BfullRow[c]; dst->BfullD[c] = src->BfullD[c]; dst->BfullCol[c] = src->BfullCol[c];
    }
  }
  size_t nh = (size_t)MAXCP * NCLS * LMAX;
  for (size_t i = 0; i < nh; i++) { dst->HL[i] += src->HL[i]; dst->HG[i] += src->HG[i]; }
}

static int Hcp[MAXCP];   // largest half-gap below each checkpoint
static void report(const Stats *st, int64_t s, int R) {
  printf("# checkpoints\n# X s H_s B_s B_row B_d B_col D_s\n");
  for (int c = 0; c < ncp; c++) {
    int H = Hcp[c];
    int B = st->Btr[c], Br = st->BtrRow[c], Bd = st->BtrD[c]; int64_t Bc = st->BtrCol[c];
    for (int e = 0; e <= c; e++) if (st->Bfull[e] > B ||
        (st->Bfull[e] == B && B > 0 &&
         witness_precedes(st->BfullRow[e], st->BfullD[e], st->BfullCol[e], Br, Bd, Bc))) {
      B = st->Bfull[e]; Br = st->BfullRow[e]; Bd = st->BfullD[e]; Bc = st->BfullCol[e];
    }
    int D = 0; for (int k = 0; k < R; k++) if (st->firstBig[k] != INT64_MAX && st->firstBig[k] + k <= cpS[c] - 1) D = k + 1;
    printf("CP %lld %lld %d %d %d %d %lld %d\n", (long long)cpX[c], (long long)cpS[c], H, B, Br, Bd, (long long)Bc + 1, D);
  }
  if (st->firstBig[R - 1] != INT64_MAX) printf("WARNING row %d still has entries >= 2: raise R\n", R - 1);
  printf("# windows N_s(k), k = 1..40, all classes (prefix sums of checkpoint deltas)\n");
  static int64_t cumL[NCLS][LMAX], cumG[NCLS][LMAX];
  memset(cumL, 0, sizeof cumL); memset(cumG, 0, sizeof cumG);
  for (int c = 0; c < ncp; c++) {
    for (int cl = 0; cl < NCLS; cl++) for (int l = 0; l < LMAX; l++) {
      cumL[cl][l] += st->HL[((size_t)c * NCLS + cl) * LMAX + l];
      cumG[cl][l] += st->HG[((size_t)c * NCLS + cl) * LMAX + l];
    }
    printf("N %lld", (long long)cpS[c]);
    for (int k = 1; k <= 40; k++) {
      int64_t tot = 0;
      for (int cl = 0; cl < NCLS; cl++) for (int l = k; l < LMAX; l++) tot += (cumL[cl][l] - cumG[cl][l]) * (int64_t)(l - k + 1);
      printf(" %lld", (long long)tot);
    }
    printf("\n");
  }
  printf("# rows (full range): row rowMax rowMaxCol zeroMax zeroMaxCol then per class c=1..%d: blk d col\n", NCLS - 1);
  for (int k = 0; k < R; k++) {
    printf("ROW %d %d %lld %d %lld", k, st->rowMax[k], (long long)st->rowMaxCol[k] + 1, st->zeroMax[k], (long long)st->zeroMaxCol[k] + 1);
    for (int c = 1; c < NCLS; c++) { int i = k * NCLS + c; printf(" %d %d %lld", st->blkMax[i], st->blkMaxD[i], (long long)st->blkMaxCol[i] + 1); }
    printf("\n");
  }
}

// ---------- naive reference: whole triangle, guido-91 semantics ----------
static int reference(int64_t s, int R) {
  // generate the first s half-gaps, doubling the sieve bound until there are enough
  cell *a = NULL; FillCtx fc = {NULL, 0, 0};
  int64_t X = 64;
  while (1) {
    a = realloc(a, sizeof(cell) * (X / 2 + 16)); fc.a = a; fc.idx = 0; fc.prev = 0;
    make_base(X); sieve_range(3, X, fill_cb, &fc); free(basep);
    if (fc.idx >= s) break;
    X *= 2;
  }
  int64_t *row = malloc(sizeof(int64_t) * s); for (int64_t j = 0; j < s; j++) row[j] = a[j];
  int B = 0, Br = -1, Bd = 0; int64_t Bc = 0; int D = -1; int64_t N[41] = {0};
  int64_t len = s;
  for (int i = 0; i < R && len > 0; i++) {
    int big = 0; for (int64_t j = 0; j < len; j++) if (row[j] >= 2) big = 1;
    if (!big && D < 0) D = i;
    // maximal stretches: groups of equal nonzero values among nonzero positions
    int64_t j = 0;
    while (j < len) {
      if (row[j] == 0) { j++; continue; }
      int64_t d = row[j], first = j, last = j; int64_t k = j + 1;
      while (k < len) { if (row[k] == 0) { k++; continue; } if (row[k] != d) break; last = k; k++; }
      // previous nonzero before first, next nonzero after last
      int64_t p = first - 1; while (p >= 0 && row[p] == 0) p--;
      int64_t q = last + 1; while (q < len && row[q] == 0) q++;
      int64_t lo = p + 1, hi = q - 1, L = hi - lo + 1;
      if (d >= 2) {
        if (L > B) { B = (int)L; Br = i; Bd = (int)d; Bc = lo; }
        for (int kk = 1; kk <= 40; kk++) {
          int64_t tot = hi - lo - kk + 2; if (tot <= 0) break;
          int64_t nod = 0, prevd = lo - 1;
          for (int64_t t = first; t <= last; t++) if (row[t] == d) { int64_t g = t - prevd - 1; if (g >= kk) nod += g - kk + 1; prevd = t; }
          { int64_t g = hi + 1 - prevd - 1; if (g >= kk) nod += g - kk + 1; }
          N[kk] += tot - nod;
        }
      }
      j = last + 1;
    }
    for (int64_t t = 0; t + 1 < len; t++) row[t] = row[t] > row[t + 1] ? row[t] - row[t + 1] : row[t + 1] - row[t];
    len--;
  }
  int H = 0; for (int64_t j2 = 0; j2 < s; j2++) if (a[j2] > H) H = a[j2];
  printf("REF s=%lld H=%d B=%d row=%d d=%d col=%lld D=%d\nREFN", (long long)s, H, B, Br, Bd, (long long)Bc + 1, D);
  for (int k = 1; k <= 40; k++) printf(" %lld", (long long)N[k]);
  printf("\n");
  return 0;
}

int main(int argc, char **argv) {
  if (argc >= 4 && !strcmp(argv[1], "--reference")) return reference(atoll(argv[2]), atoi(argv[3]));
  int shard_mode = 0, shard_index = 0, shard_count = 1, arg0 = 1;
  if (argc > 1 && !strcmp(argv[1], "--shard")) {
    if (argc < 8) { fprintf(stderr, "usage: blocks --shard index count X R W cp1 cp2 ...\n"); return 1; }
    shard_mode = 1; shard_index = atoi(argv[2]); shard_count = atoi(argv[3]); arg0 = 4;
  }
  if (argc < arg0 + 4) {
    fprintf(stderr, "usage: blocks [--shard index count] X R W cp1 cp2 ...\n");
    return 1;
  }
  int64_t X = atoll(argv[arg0]); int R = atoi(argv[arg0 + 1]); int64_t W = atoll(argv[arg0 + 2]);
  ncp = argc - arg0 - 3; if (ncp > MAXCP) return 1;
  if (X < 3 || R < 1 || W < 1 || (shard_mode &&
      (shard_index < 0 || shard_count < 1 || shard_index >= shard_count))) {
    fprintf(stderr, "invalid scan or shard parameters\n"); return 1;
  }
  for (int i = 0; i < ncp; i++) {
    cpX[i] = atoll(argv[arg0 + 3 + i]);
    if (cpX[i] < 3 || cpX[i] > X || (i > 0 && cpX[i] <= cpX[i - 1])) {
      fprintf(stderr, "checkpoints must be strictly increasing and in [3, X]\n"); return 1;
    }
  }
  make_base(X);
  int T = omp_get_max_threads();
  int64_t NR64 = X / 200000000; if (NR64 < 4 * T) NR64 = 4 * T;   // ranges of at most 2e8 values
  NR = (int)NR64; step = (X + NR - 1) / NR; Xs = X;
  cc = calloc(NR, sizeof(CountCtx)); off = calloc(NR + 1, sizeof(int64_t));
  double t0 = omp_get_wtime();
  int rstart = 0, rstop = NR;
  int64_t s;
  if (shard_mode) {
    if (shard_count > NR) { fprintf(stderr, "shard count exceeds sieve range count\n"); return 1; }
    rstart = (int)((int64_t)NR * shard_index / shard_count);
    rstop = (int)((int64_t)NR * (shard_index + 1) / shard_count);
    // By formula: odd primes below X, below each checkpoint, and below the first owned range.
    int64_t q[MAXCP + 2];
    #pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < ncp + 2; i++) q[i] = odd_primes_below(i == 0 ? X : i == 1 ? range_lo(rstart) : cpX[i - 2]);
    s = q[0] - 1;
    for (int c = 0; c < ncp; c++) cpS[c] = q[c + 2] - 1;
    off[rstart] = q[1]; wlo = whi = rstart;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int r = rstart; r < rstop; r++) count_range(r);
    for (int r = rstart; r < rstop; r++) off[r + 1] = off[r] + cc[r].count;
    whi = rstop;
  } else {
    #pragma omp parallel for schedule(dynamic, 1)
    for (int r = 0; r < NR; r++) count_range(r);
    for (int r = 0; r < NR; r++) off[r + 1] = off[r] + cc[r].count;
    for (int c = 0; c < ncp; c++) { int64_t n = 0; for (int r = 0; r < NR; r++) n += cc[r].cpcount[c]; cpS[c] = n - 1; }
    s = off[NR] - 1; wlo = 0; whi = NR;
  }
  fprintf(stderr, "odd primes below %lld: %lld, half-gaps %lld (count %.1fs)\n", (long long)X, (long long)(s + 1), (long long)s, omp_get_wtime() - t0);
  // Stream the half-gaps in superblocks of consecutive sieve ranges, so memory stays bounded.
  // A superblock owning ranges [r0, r1) buffers ranges [r0 - 1, r1 + 1): one range of warm-up
  // before and one of margin after (each range must hold enough half-gaps; checked in run_task).
  if (shard_mode && (rstart >= rstop || GAPIDX(rstart) >= GAPIDX(rstop))) {
    fprintf(stderr, "shard owns no half-gaps; reduce the shard count\n"); return 1;
  }
  int64_t own0 = 0, own1 = 0;
  int64_t ntask = 16 * T;
  Stats *ts = malloc(sizeof(Stats) * T);
  for (int t = 0; t < T; t++) stats_init(&ts[t], R);
  for (int c = 0; c < ncp; c++) Hcp[c] = 0;
  cell *a = NULL; size_t a_capacity = 0;
  int nsb = 0;
  for (int r0 = rstart; r0 < rstop; ) {
    int r1;
    if (shard_mode) r1 = rstop;
    else {
      r1 = r0 + 1;
      while (r1 < NR && off[r1 + 1] - off[r0] <= SBGAPS) r1++;
    }
    int64_t c0 = GAPIDX(r0), c1 = r1 < NR ? GAPIDX(r1) : s;
    int rb0 = r0 > 0 ? r0 - 1 : 0;
    int64_t warm_start = c0 > WARM ? c0 - WARM : 0;
    extend_down(rb0);
    while (rb0 > 0 && GAPIDX(rb0) > warm_start) { rb0--; extend_down(rb0); }
    int rb1 = r1 < NR ? r1 + 1 : NR;
    int64_t margin_end = c1 + 65536 + W + R;
    if (margin_end > s) margin_end = s;
    extend_up(rb1);
    while (rb1 < NR && GAPIDX(rb1) < margin_end) { rb1++; extend_up(rb1); }
    for (int q = rb0 - 1; q >= 0; q--) { extend_down(q); if (cc[q].count) break; }  // last prime before rb0
    if (shard_mode) {
      if (!check_counts(s)) return 2;
      fprintf(stderr, "shard counts checked: sieved ranges %d..%d of %d (%.1fs)\n",
              wlo, whi - 1, NR, omp_get_wtime() - t0);
      own0 = c0; own1 = c1;
    }
    int64_t abase = GAPIDX(rb0), aend = rb1 < NR ? GAPIDX(rb1) : s;
    size_t needed = (size_t)(aend - abase) + 16;
    if (needed > a_capacity) {
      cell *grown = realloc(a, sizeof(cell) * needed);
      if (!grown) { fprintf(stderr, "could not allocate half-gap buffer\n"); return 2; }
      a = grown; a_capacity = needed;
    }
    #pragma omp parallel for schedule(dynamic, 1)
    for (int r = rb0; r < rb1; r++) {
      if (!cc[r].count) continue;
      int64_t prevLast = 0; for (int q = r - 1; q >= 0; q--) if (cc[q].count) { prevLast = cc[q].last; break; }
      FillCtx fc = {a, GAPIDX(r) - abase, prevLast};
      sieve_range(range_lo(r), range_lo(r + 1), fill_cb, &fc);
    }
    if (c1 <= c0) { fprintf(stderr, "scan range owns no half-gaps\n"); return 2; }
    for (int c = 0; c < ncp; c++) {
      int64_t e = c1 < cpS[c] ? c1 : cpS[c];
      for (int64_t j = c0; j < e; j++) if (a[j - abase] > Hcp[c]) Hcp[c] = a[j - abase];
    }
    int64_t tstep = (c1 - c0 + ntask - 1) / ntask;
    #pragma omp parallel
    {
      int t = omp_get_thread_num();
      cell *buf = malloc(sizeof(cell) * (W + R + 1));
      RowState *rs = malloc(sizeof(RowState) * R);
      #pragma omp for schedule(dynamic, 1)
      for (int64_t q = 0; q < ntask; q++) {
        int64_t q0 = c0 + q * tstep, q1 = q0 + tstep < c1 ? q0 + tstep : c1;
        if (q0 < q1) run_task(&ts[t], a, abase, aend, s, R, W, q0, q1, buf, rs);
      }
      free(buf); free(rs);
    }
    nsb++;
    fprintf(stderr, "%s %d: half-gaps %lld..%lld done (%.1fs)\n",
            shard_mode ? "shard range" : "superblock", nsb,
            (long long)c0, (long long)c1, omp_get_wtime() - t0);
    if (shard_mode) break;
    r0 = r1;
  }
  for (int t = 1; t < T; t++) stats_merge(&ts[0], &ts[t], R);
  fprintf(stderr, "analysis done (%.1fs)\n", omp_get_wtime() - t0);
  printf("# X=%lld R=%d half-gaps=%lld threads=%d\n", (long long)X, R, (long long)s, T);
  if (shard_mode) printf("# shard=%d shards=%d columns=%lld..%lld\n", shard_index, shard_count,
                         (long long)own0, (long long)own1);
  report(&ts[0], s, R);
  return 0;
}
