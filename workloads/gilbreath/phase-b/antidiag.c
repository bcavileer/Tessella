// Phase B: antidiagonal completeness for the halved prime gaps (Muney; Perez Ibarra and
// Flores Rodriguez, arXiv 2612.17568, Remark 10.4(a), checked there to 10^9). Their top row is
// (p_{j+3} - p_{j+2})/2 - 1, one less than ours, and lower rows agree; on our array test (*) is
// their "stronger" check (top entry counted one higher). Lean: Core/GilbreathWindow.lean proves
// (*) <-> completeness (complete_iff) and the truncation step (test_append).
//
// Top row b_0, b_1, ...: b_n = (p_{n+1} - p_n) / 2 over the odd primes 3, 5, 7, ...
// T(0, c) = b_c, T(k+1, c) = |T(k, c) - T(k, c+1)|. Gilbreath's conjecture says T(k, 0) is 0 or 1.
// After b_0..b_e, the last antidiagonal is d_k = T(k, e-k), k = 0..e. A next half-gap y keeps the
// new left-diagonal entry in {0, 1} iff the chain x_0 = y, x_{k+1} = |x_k - d_k| ends in {0, 1}.
// Backwards: S_{e+1} = {0, 1}, S_k = {x >= 0 : |x - d_k| in S_{k+1}}. If S_{k+1} = [0, s] and
// d_k <= s then S_k = [0, d_k + s]. So if
//      d_k <= 1 + sum_{j > k} d_j   for every k,                                   (*)
// the valid next half-gaps are exactly 0 .. 1 + sigma, sigma = sum of the antidiagonal: the set
// is complete (no holes). (*) is equivalent to  max_k (P_{k-1} + 2 d_k) <= 1 + P_e, where P is the
// running prefix sum, so it can be checked row by row. Entries 0 and 1 always satisfy (*), so
// only entries >= 2 enter the maximum; the slack 1 + P_e - max is then the least margin at an
// entry >= 2 (1 + P_e if there is none).
//
// Truncation to K rows: if every entry of row K-1 is <= 1 (checked over all columns), then
// d_k is 0 or 1 for k >= K, so (*) holds there, and dropping those terms from the right side of
// (*) for k < K only makes the test stricter. Antidiagonals that pass the truncated test are
// complete; ones that fail are reported as undecided (none expected).
//
// Build: gcc -O3 -march=native -fopenmp antidiag.c -o antidiag -lm
// Run:   ./antidiag X K ntask > out.txt       (all odd primes below X, K rows)
//        ./antidiag --reference s              (brute-force valid sets over the first s half-gaps)
//        ./antidiag --shard i count X K ntask  (one range, with task records for merging)
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>

typedef uint16_t cell;
#define W 16384     // antidiagonals per chunk
#ifndef DELTA
#define DELTA 400000 // values sieved before each task's range (enough for > K preceding gaps)
#endif

static void die(const char *message) {
  fprintf(stderr, "antidiag: %s\n", message);
  exit(1);
}

static int64_t *basep; static int nbase;
static void make_base(int64_t X) {
  int64_t r = (int64_t)sqrt((double)X) + 2;
  char *c = calloc(r + 1, 1); basep = malloc(sizeof(int64_t) * (r + 1)); nbase = 0;
  if (!c || !basep) die("cannot allocate base sieve");
  for (int64_t i = 2; i <= r; i++) if (!c[i]) { basep[nbase++] = i; for (int64_t j = i * i; j <= r; j += i) c[j] = 1; }
  free(c);
}
// Odd primes in [lo, hi), appended to *out (grown as needed).
#define SEG (1 << 20)
static int64_t sieve_into(int64_t lo, int64_t hi, int64_t **out, int64_t *cap) {
  if (lo < 3) lo = 3;
  int64_t n = 0; char *seg = malloc(SEG);
  if (!seg) die("cannot allocate segmented sieve");
  for (int64_t s = lo; s < hi; s += SEG) {
    int64_t e = s + SEG < hi ? s + SEG : hi;
    memset(seg, 0, e - s);
    for (int k = 0; k < nbase; k++) {
      int64_t p = basep[k]; if (p * p >= e) break;
      int64_t st = ((s + p - 1) / p) * p; if (st < p * p) st = p * p;
      for (int64_t j = st; j < e; j += p) seg[j - s] = 1;
    }
    for (int64_t m = s; m < e; m++) if (!seg[m - s] && (m & 1)) {
      if (n == *cap) {
        *cap = *cap ? 2 * *cap : 1 << 20;
        int64_t *grown = realloc(*out, sizeof(int64_t) * *cap);
        if (!grown) die("cannot allocate sieved primes");
        *out = grown;
      }
      (*out)[n++] = m;
    }
  }
  free(seg); return n;
}

typedef struct {
  int64_t checked, undecided, firstUndecidedP;
  int64_t minSlack, minSlackP;     // min over antidiagonals of 1 + P_e - max_k(P_{k-1} + 2 d_k)
  int rowKmax;                     // max entry of row K-1
  int lastBig;                     // deepest row with an entry > 1
  int64_t maxSum, maxSumP;         // largest truncated antidiagonal sum
} Stats;
static void stats_init(Stats *s) { memset(s, 0, sizeof *s); s->minSlack = INT64_MAX; s->lastBig = -1; }
static void stats_merge(Stats *a, const Stats *b) {
  a->checked += b->checked;
  if (b->undecided && (!a->undecided || b->firstUndecidedP < a->firstUndecidedP)) a->firstUndecidedP = b->firstUndecidedP;
  a->undecided += b->undecided;
  if (b->minSlack < a->minSlack || (b->minSlack == a->minSlack && b->minSlackP < a->minSlackP)) { a->minSlack = b->minSlack; a->minSlackP = b->minSlackP; }
  if (b->rowKmax > a->rowKmax) a->rowKmax = b->rowKmax;
  if (b->lastBig > a->lastBig) a->lastBig = b->lastBig;
  if (b->maxSum > a->maxSum) { a->maxSum = b->maxSum; a->maxSumP = b->maxSumP; }
}

// Ceil-sized tasks, clipping trailing (possibly empty) ranges to the shard's upper bound.
static int64_t task_edge(int64_t lo, int64_t hi, int64_t step, int t) {
  __int128 edge = lo + (__int128)t * step;
  return edge < hi ? (int64_t)edge : hi;
}

// Exact check of (*) for the short antidiagonals e < K-1 at the very start (no truncation).
static void check_start(const cell *b, const int64_t *pr, int K, Stats *per, int64_t step) {
  size_t n = K;
  cell *T = malloc(sizeof(cell) * n * n);
  if (!T) die("cannot allocate startup triangle");
  for (int c = 0; c < K; c++) T[c] = b[c];
  for (int k = 1; k < K; k++) for (int c = 0; c + k < K; c++) { int x = T[(k-1)*n+c], y = T[(k-1)*n+c+1]; T[k*n+c] = x > y ? x - y : y - x; }
  for (int e = 0; e < K - 1; e++) {
    Stats *st = &per[step ? pr[e + 1] / step : 0];
    int64_t P = 0, Mx = 0;
    for (int k = 0; k <= e; k++) { int64_t d = T[k*n + e - k]; if (d >= 2 && P + 2*d > Mx) Mx = P + 2*d; P += d; }
    int64_t slack = 1 + P - Mx; st->checked++;
    if (slack < 0) { if (!st->undecided) st->firstUndecidedP = pr[e+1]; st->undecided++; }
    if (slack < st->minSlack) { st->minSlack = slack; st->minSlackP = pr[e+1]; }
  }
  free(T);
}

// Antidiagonals ending at local gap index e in [e0, e1), e0 >= K-1. b[i] = (pr[i+1]-pr[i])/2.
static void check_range(const cell *b, const int64_t *pr, int64_t e0, int64_t e1, int K, Stats *st) {
  int L = W + K;
  size_t bytes = (sizeof(cell) * (L + 64) + 63) & ~(size_t)63;
  cell *r0 = aligned_alloc(64, bytes), *r1 = aligned_alloc(64, bytes);
  uint32_t *P = aligned_alloc(64, sizeof(uint32_t) * W), *Mx = aligned_alloc(64, sizeof(uint32_t) * W);
  if (!r0 || !r1 || !P || !Mx) die("cannot allocate task rows");
  for (int64_t E = e0; E < e1; E += W) {
    int nw = (int)((e1 - E) < W ? (e1 - E) : W);
    int64_t base = E - (K - 1);              // column of r[k][0]; antidiagonal e uses column e-k
    int len = nw + K - 1;                    // columns base .. E+nw-1 of row 0
    for (int c = 0; c < len; c++) r0[c] = b[base + c];
    memset(P, 0, sizeof(uint32_t) * nw); memset(Mx, 0, sizeof(uint32_t) * nw);
    cell *cur = r0, *nxt = r1;
    for (int k = 0; k < K; k++) {
      // row k is valid on local columns 0 .. len-1-k; antidiagonal i (e = E+i) reads column (K-1-k)+i
      const cell *d = cur + (K - 1 - k);
      int big = 0;
      for (int i = 0; i < nw; i++) {
        uint32_t v = d[i], t = v >= 2 ? P[i] + 2 * v : 0;   // entries 0 and 1 always pass (*)
        Mx[i] = t > Mx[i] ? t : Mx[i];
        P[i] += v;
        big |= v > 1;
      }
      if (big && k > st->lastBig) st->lastBig = k;
      if (k == K - 1) { for (int i = 0; i < nw; i++) if (d[i] > st->rowKmax) st->rowKmax = d[i]; }
      if (k + 1 < K) {
        int nl = len - 1 - k;
        for (int c = 0; c < nl; c++) { int x = cur[c], y = cur[c+1]; nxt[c] = (cell)(x > y ? x - y : y - x); }
        cell *t = cur; cur = nxt; nxt = t;
      }
    }
    for (int i = 0; i < nw; i++) {
      int64_t slack = 1 + (int64_t)P[i] - (int64_t)Mx[i];
      int64_t p = pr[E + i + 1];
      st->checked++;
      if (slack < 0) { if (!st->undecided) st->firstUndecidedP = p; st->undecided++; }
      if (slack < st->minSlack) { st->minSlack = slack; st->minSlackP = p; }
      if ((int64_t)P[i] > st->maxSum) { st->maxSum = P[i]; st->maxSumP = p; }
    }
  }
  free(r0); free(r1); free(P); free(Mx);
}

static cell *make_gaps(const int64_t *pr, int64_t count) {
  cell *b = malloc(sizeof(cell) * count);
  if (!b) die("cannot allocate half-gaps");
  for (int64_t i = 0; i < count; i++) {
    int64_t gap = (pr[i + 1] - pr[i]) / 2;
    if (gap > UINT16_MAX) die("gap overflow");
    b[i] = (cell)gap;
  }
  return b;
}

static int64_t shard_arg(const char *text, int64_t min, int64_t max) {
  char *end;
  errno = 0;
  intmax_t value = strtoimax(text, &end, 10);
  if (errno || end == text || *end || value < min || value > max) {
    fprintf(stderr, "antidiag: invalid shard argument '%s' (expected %" PRId64 "..%" PRId64 ")\n",
            text, min, max);
    exit(1);
  }
  return (int64_t)value;
}

static void write_stats(const Stats *st) {
  printf(" %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64
         " %d %d %" PRId64 " %" PRId64 "\n",
         st->checked, st->undecided, st->firstUndecidedP, st->minSlack, st->minSlackP,
         st->rowKmax, st->lastBig, st->maxSum, st->maxSumP);
}

static int run_shard(int argc, char **argv) {
  if (argc != 7) die("usage: antidiag --shard i count X K ntask");
  int count = (int)shard_arg(argv[3], 1, INT_MAX);
  int shard = (int)shard_arg(argv[2], 0, count - 1);
  int64_t X = shard_arg(argv[4], 1, INT64_MAX / 2);
  // P and Mx must accommodate K half-gaps plus one extra copy of a 16-bit gap.
  int K = (int)shard_arg(argv[5], 1, UINT16_MAX);
  int ntask = (int)shard_arg(argv[6], 1, INT_MAX);
  int64_t lo = (__int128)shard * X / count;
  int64_t hi = (__int128)(shard + 1) * X / count;
  int64_t step = (hi - lo + ntask - 1) / ntask;
  make_base(X);
  Stats *per = malloc(sizeof(Stats) * ntask);
  if (!per) die("cannot allocate task statistics");
  for (int t = 0; t < ntask; t++) stats_init(&per[t]);

  int64_t startup_end = 3;
  if (shard == 0) {
    int64_t *pr = NULL, cap = 0;
    for (int64_t bound = X < 64 ? X : 64;; bound = bound < X / 2 ? bound * 2 : X) {
      if (sieve_into(3, bound, &pr, &cap) >= K + 1) break;
      if (bound == X) die("X too small for K+1 odd primes");
    }
    if (K > 1 && hi <= pr[K - 1]) die("shard 0 must contain the first K odd primes");
    if (K > 1) {
      startup_end = pr[K - 1];
      cell *b = make_gaps(pr, K);
      check_start(b, pr, K, per, step);
      free(b);
    }
    free(pr);
  }

  #pragma omp parallel for schedule(dynamic, 1)
  for (int t = 0; t < ntask; t++) {
    int64_t a = task_edge(lo, hi, step, t), b = task_edge(lo, hi, step, t + 1);
    int64_t first = a > startup_end ? a : startup_end + 1;
    if (first >= b) continue;
    int64_t lookback = DELTA;
    int64_t from, np, p;
    int64_t *pr = NULL, cap = 0;
    for (;;) {
      from = first - lookback;
      if (from < 3) from = 3;
      np = sieve_into(from, b, &pr, &cap);
      p = 0;
      while (p < np && pr[p] < first) p++;
      if (p >= K || p == np || from == 3) break;
      free(pr);
      pr = NULL;
      cap = 0;
      int64_t available = first - 3;
      lookback = lookback > available / 2 ? available : lookback * 2;
    }
    if (p < np) {
      if (p < K) {
        fprintf(stderr, "antidiag: task %d: insufficient preceding primes for %" PRId64 "\n",
                t, pr[p]);
        exit(1);
      }
      cell *gaps = make_gaps(pr, np - 1);
      check_range(gaps, pr, p - 1, np - 1, K, &per[t]);
      free(gaps);
    }
    free(pr);
  }

  printf("# shard=%d shards=%d X=%" PRId64 " K=%d lo=%" PRId64 " hi=%" PRId64 "\n",
         shard, count, X, K, lo, hi);
  Stats total; stats_init(&total);
  for (int t = 0; t < ntask; t++) {
    printf("TASK %" PRId64 " %" PRId64, task_edge(lo, hi, step, t), task_edge(lo, hi, step, t + 1));
    write_stats(&per[t]);
    stats_merge(&total, &per[t]);
  }
  printf("SHARD_END");
  write_stats(&total);
  if (fflush(stdout) == EOF || ferror(stdout)) die("cannot write shard output");
  free(per);
  free(basep);
  return 0;
}

// Brute force: for each e, the exact valid set of next half-gaps y, and whether it equals
// [0, 1 + sigma]; compared with test (*) on the full antidiagonal.
static int reference(int s) {
  make_base(1000000);
  int64_t *pr = NULL, cap = 0; int64_t np = sieve_into(3, 1000000, &pr, &cap);
  if (np < s + 2) { fprintf(stderr, "too few primes\n"); return 1; }
  int n = s; int *T = malloc(sizeof(int) * n * n);
  for (int c = 0; c < n; c++) T[c] = (int)((pr[c+1] - pr[c]) / 2);
  for (int k = 1; k < n; k++) for (int c = 0; c + k < n; c++) T[k*n+c] = abs(T[(k-1)*n+c] - T[(k-1)*n+c+1]);
  int bad = 0, holes = 0, nextOk = 0;
  for (int e = 0; e < n - 1; e++) {
    int64_t sig = 0, P = 0, Mx = 0;
    for (int k = 0; k <= e; k++) { int64_t d = T[k*n+e-k]; sig += d; if (P + 2*d > Mx) Mx = P + 2*d; P += d; }
    int star = (1 + P - Mx) >= 0;
    int complete = 1;
    for (int64_t y = 0; y <= 1 + sig + 3; y++) {
      int64_t x = y; for (int k = 0; k <= e; k++) { int64_t d = T[k*n+e-k]; x = x > d ? x - d : d - x; }
      int ok = x <= 1, want = y <= 1 + sig;
      if (ok != want) complete = 0;
    }
    if (!complete) holes++;
    if (star != complete) bad++;
    // the actual next half-gap is valid (this is Gilbreath's conjecture for the next row)
    if (T[(e+1)*n + 0] <= 1 && T[0*n + e + 1] <= 1 + sig) nextOk++;
  }
  printf("reference s=%d antidiagonals=%d incomplete=%d test-mismatch=%d next-in-window=%d\n", s, n - 1, holes, bad, nextOk);
  return bad ? 1 : 0;
}

int main(int argc, char **argv) {
  if (argc >= 2 && !strcmp(argv[1], "--shard")) return run_shard(argc, argv);
  if (argc >= 3 && !strcmp(argv[1], "--reference")) return reference(atoi(argv[2]));
  if (argc < 4) { fprintf(stderr, "usage: %s X K ntask | --reference s\n", argv[0]); return 1; }
  int64_t X = atoll(argv[1]); int K = atoi(argv[2]); int ntask = atoi(argv[3]);
  make_base(X);
  double t0 = omp_get_wtime();
  Stats tot; stats_init(&tot);
  Stats *per = malloc(sizeof(Stats) * ntask);
  int64_t step = (X + ntask - 1) / ntask;
  #pragma omp parallel for schedule(dynamic, 1)
  for (int t = 0; t < ntask; t++) {
    Stats st; stats_init(&st);
    int64_t lo = (int64_t)t * step, hi = lo + step < X ? lo + step : X;
    if (lo < 3) lo = 3;
    if (lo >= hi) { per[t] = st; continue; }
    int64_t from = t == 0 ? 3 : lo - DELTA; if (from < 3) from = 3;
    int64_t *pr = NULL, cap = 0; int64_t np = sieve_into(from, hi, &pr, &cap);
    if (np >= 2) {
      cell *b = make_gaps(pr, np - 1);
      // antidiagonals whose last gap ends at a prime in [lo, hi): local gap e with pr[e+1] >= lo
      int64_t e0 = 0; while (e0 + 1 < np && pr[e0 + 1] < lo) e0++;
      int64_t e1 = np - 1;
      if (t == 0) { if (np - 1 < K) { fprintf(stderr, "X too small\n"); exit(1); } check_start(b, pr, K, &st, 0); e0 = K - 1; }
      else if (e0 < K - 1) { fprintf(stderr, "task %d: only %lld preceding gaps\n", t, (long long)e0); exit(1); }
      if (e0 < e1) check_range(b, pr, e0, e1, K, &st);
      free(b);
    }
    free(pr);
    per[t] = st;
  }
  for (int t = 0; t < ntask; t++) stats_merge(&tot, &per[t]);
  // running summary at task boundaries (checkpoints at multiples of X/ntask)
  printf("# antidiagonal completeness, odd primes below %lld, K=%d rows, %d tasks, %.1fs\n", (long long)X, K, ntask, omp_get_wtime() - t0);
  // CP lines: running totals (checked, undecided, rowKmax, lastBig) and, for the antidiagonals
  // ending in this segment only, the least slack and the largest truncated sum.
  printf("# CP X_hi checked undecided rowKmax lastBig | segment: minSlack minSlackP maxSum maxSumP\n");
  Stats run, seg; stats_init(&run); stats_init(&seg);
  for (int t = 0; t < ntask; t++) {
    stats_merge(&run, &per[t]); stats_merge(&seg, &per[t]);
    int64_t hi = ((int64_t)t + 1) * step < X ? ((int64_t)t + 1) * step : X;
    int last = t == ntask - 1;
    if (last || ((t + 1) % ((ntask + 39) / 40) == 0)) {  // about 40 lines
      printf("CP %lld %lld %lld %d %d | %lld %lld %lld %lld\n", (long long)hi, (long long)run.checked, (long long)run.undecided,
             run.rowKmax, run.lastBig, (long long)seg.minSlack, (long long)seg.minSlackP, (long long)seg.maxSum, (long long)seg.maxSumP);
      stats_init(&seg);
    }
  }
  printf("TOTAL checked %lld undecided %lld firstUndecidedP %lld minSlack %lld at %lld rowKmax %d lastBig %d\n",
         (long long)tot.checked, (long long)tot.undecided, (long long)tot.firstUndecidedP, (long long)tot.minSlack, (long long)tot.minSlackP, tot.rowKmax, tot.lastBig);
  int certified = tot.rowKmax <= 1 && tot.undecided == 0;
  printf("%s\n", certified ? "VERDICT every antidiagonal complete" :
                  tot.rowKmax > 1 ? "VERDICT truncation not valid: raise K" : "VERDICT some antidiagonals undecided");
  return certified ? 0 : 1;
}
