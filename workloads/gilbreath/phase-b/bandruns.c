/* Long zero runs in the whole triangle of halved prime gaps.

   Usage: bandruns X R0 TMIN [--random SEED]

   Row 0 is the sequence of halved gaps between consecutive odd primes below X (S of them).
   Rows 0..R0-1 are computed exactly with 16-bit cells.  Row R0 must be 0/1-valued (the
   program checks), and from there on the rows follow exclusive or, so they are advanced as
   bitsets down to the last row of the triangle.  Every maximal run of zeros of length at least
   TMIN (TMIN >= 31) in every row is printed as

       RUN row start length

   with 0-based columns.  A run that reaches the right edge of the triangle (column S-1-row) is
   cut there.  With --random SEED, row 0 is SEED-generated fair bits in place of the half-gaps
   (same S), as a control.

   Bit phase: a run of at least 31 zeros contains an aligned 16-bit chunk of zeros, so each
   row is screened for zero chunks and only those are measured.  A run is reported once, at
   the first aligned zero chunk it contains.  Rows are advanced in tiles of T rows: each thread
   copies its column chunk plus a right halo of H words, advances it T rows locally, and writes
   its chunk back.  Bit j of row i+1 depends only on bits j and j+1 of row i, so the halo
   makes the chunk exact for T rows.

   Build: gcc -O3 -march=native -fopenmp bandruns.c -o bandruns */
#include <inttypes.h>
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int64_t row, start; int32_t len; } run_t;
typedef struct { run_t *v; size_t n, cap; } runs_t;

static void push(runs_t *r, int64_t row, int64_t start, int32_t len) {
  if (r->n == r->cap) {
    r->cap = r->cap ? 2 * r->cap : 1024;
    r->v = realloc(r->v, r->cap * sizeof(run_t));
    if (!r->v) { fprintf(stderr, "out of memory\n"); exit(2); }
  }
  r->v[r->n++] = (run_t){row, start, len};
}

static int cmp_run(const void *a, const void *b) {
  const run_t *x = a, *y = b;
  if (x->row != y->row) return x->row < y->row ? -1 : 1;
  return x->start < y->start ? -1 : x->start > y->start;
}

/* Half-gaps of the odd primes below X; returns their number. */
static int64_t half_gaps(int64_t X, uint16_t **out) {
  int64_t lim = (int64_t)sqrt((double)X) + 1;
  char *small = calloc(lim + 1, 1);
  int64_t *bp = malloc(sizeof(int64_t) * (lim + 1)); int64_t nb = 0;
  for (int64_t i = 2; i <= lim; i++) if (!small[i]) {
    if (i > 2) bp[nb++] = i;
    for (int64_t j = i * i; j <= lim; j += i) small[j] = 1;
  }
  int64_t cap = (int64_t)(1.3 * X / log((double)X)) + 1000, n = 0, prev = 0;
  uint16_t *a = malloc(cap * sizeof(uint16_t));
  const int64_t SEG = 1 << 20;            /* odd numbers per segment */
  char *seg = malloc(SEG);
  for (int64_t lo = 3; lo < X; lo += 2 * SEG) {   /* segment holds lo, lo+2, ... */
    int64_t cnt = SEG; if (lo + 2 * (cnt - 1) >= X) cnt = (X - lo + 1) / 2;
    memset(seg, 0, cnt);
    for (int64_t t = 0; t < nb; t++) {
      int64_t p = bp[t]; if (p * p > lo + 2 * (cnt - 1)) break;
      int64_t s = p * p; if (s < lo) { s = ((lo + p - 1) / p) * p; if (!(s & 1)) s += p; }
      for (int64_t m = (s - lo) / 2; m < cnt; m += p) seg[m] = 1;
    }
    for (int64_t m = 0; m < cnt; m++) if (!seg[m]) {
      int64_t p = lo + 2 * m;
      if (prev) {
        if (n == cap) { cap *= 2; a = realloc(a, cap * sizeof(uint16_t)); }
        int64_t g = (p - prev) / 2; if (g > 65535) { fprintf(stderr, "gap overflow\n"); exit(1); }
        a[n++] = (uint16_t)g;
      }
      prev = p;
    }
  }
  free(seg); free(small); free(bp);
  *out = a; return n;
}

static inline int top_bit(uint64_t w) { return 63 - __builtin_clzll(w); }

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: bandruns X R0 TMIN [--random SEED]\n"); return 1; }
  int64_t X = atoll(argv[1]); int R0 = atoi(argv[2]); int TMIN = atoi(argv[3]);
  int random_mode = argc >= 6 && !strcmp(argv[4], "--random");
  uint64_t seed = random_mode ? strtoull(argv[5], 0, 10) : 0;
  if (X < 100 || R0 < 1 || TMIN < 31) { fprintf(stderr, "need X >= 100, R0 >= 1, TMIN >= 31\n"); return 1; }
  double t0 = omp_get_wtime();
  uint16_t *a; int64_t S = half_gaps(X, &a);
  if (random_mode) {
    uint64_t x = seed * 0x9E3779B97F4A7C15ULL + 1;
    for (int64_t j = 0; j < S; j++) {
      x ^= x << 13; x ^= x >> 7; x ^= x << 17;
      a[j] = (uint16_t)(x >> 63);
    }
  }
  fprintf(stderr, "half-gaps %" PRId64 " (%.1fs)\n", S, omp_get_wtime() - t0);
  printf("# bandruns X=%" PRId64 " S=%" PRId64 " R0=%d TMIN=%d mode=%s seed=%" PRIu64 "\n",
         X, S, R0, TMIN, random_mode ? "random" : "primes", seed);
  if (R0 >= S) { fprintf(stderr, "R0 must be below S\n"); return 1; }

  runs_t all = {0};
  /* Exact phase: rows 0..R0-1, then row R0. */
  uint16_t *b = malloc(S * sizeof(uint16_t));
  for (int r = 0; r < R0; r++) {
    int64_t len = S - r;
    for (int64_t j = 0, st = -1; j <= len; j++) {
      int zero = j < len && a[j] == 0;
      if (zero && st < 0) st = j;
      if (!zero && st >= 0) { if (j - st >= TMIN) push(&all, r, st, (int32_t)(j - st)); st = -1; }
    }
#pragma omp parallel for schedule(static)
    for (int64_t j = 0; j < len - 1; j++) b[j] = a[j] > a[j + 1] ? a[j] - a[j + 1] : a[j + 1] - a[j];
    uint16_t *t = a; a = b; b = t;
  }
  int64_t len0 = S - R0;
  for (int64_t j = 0; j < len0; j++)
    if (a[j] > 1) { fprintf(stderr, "row %d holds %d at column %" PRId64 "; raise R0\n", R0, a[j], j); return 3; }
  fprintf(stderr, "exact rows 0..%d done (%.1fs)\n", R0 - 1, omp_get_wtime() - t0);

  /* Bit phase.  Global words g[PAD + k] hold columns 64k..64k+63; two pad words on the left,
     and ones beyond the row on the right. */
  const int T = 2048, H = T / 64 + 4, PAD = 2;
  int64_t NW0 = (len0 + 63) / 64;
  int64_t GW = PAD + NW0 + H + 4;
  uint64_t *g = malloc(GW * sizeof(uint64_t));
  for (int64_t k = 0; k < GW; k++) g[k] = ~0ULL;
  for (int64_t k = 0; k < NW0; k++) {
    uint64_t w = 0;
    for (int bit = 0; bit < 64; bit++) {
      int64_t j = 64 * k + bit;
      if (j >= len0 || a[j]) w |= 1ULL << bit;
    }
    g[PAD + k] = w;
  }
  free(a); free(b);
  int64_t last = S - TMIN;           /* rows beyond have fewer than TMIN entries */
  int nth = omp_get_max_threads();
  runs_t *tr = calloc(nth, sizeof(runs_t));
  int64_t overflow = 0, nwact = 0;

#pragma omp parallel reduction(+:overflow)
  {
    int tid = omp_get_thread_num(), nt = omp_get_num_threads();
    int64_t maxc = NW0 / nt + 2;
    uint64_t *loc = malloc((maxc + PAD + H + 2) * sizeof(uint64_t));
    for (int64_t i0 = R0; i0 <= last; i0 += T) {
#pragma omp single
      nwact = (S - i0 + 63) / 64;
      int64_t a0 = nwact * tid / nt, b0 = nwact * (tid + 1) / nt, cw = b0 - a0;
      int64_t nl = cw + PAD + H;     /* local words: [a0-PAD, b0+H) */
      memcpy(loc, g + a0, nl * sizeof(uint64_t));
#pragma omp barrier
      int steps = (int)((last - i0 + 1) < T ? (last - i0 + 1) : T);
      for (int t = 0; t < steps; t++) {
        int64_t row = i0 + t, len = S - row;
        uint64_t p2 = ~0ULL, p1 = ~0ULL;   /* row-`row` values of words k-2 and k-1 */
        for (int64_t k = 0; k < nl - 1; k++) {
          uint64_t c = loc[k], n1 = loc[k + 1];
          if (k >= PAD && k < PAD + cw) {
            uint64_t z = (c - 0x0001000100010001ULL) & ~c & 0x8000800080008000ULL;
            if (z) {
              int64_t kg = a0 + (k - PAD);           /* global word (column 64*kg) */
              uint64_t n2 = loc[k + 2];
              for (int l = 0; l < 4; l++) {
                if ((c >> (16 * l)) & 0xFFFF) continue;
                int64_t cs = 64 * kg + 16 * l;
                if (cs + 16 > len) continue;
                int64_t st, en;
                uint64_t m = l ? c & ((1ULL << (16 * l)) - 1) : 0;
                if (m) st = 64 * kg + top_bit(m) + 1;
                else if (p1) st = 64 * (kg - 1) + top_bit(p1) + 1;
                else if (p2) st = 64 * (kg - 2) + top_bit(p2) + 1;
                else { st = 64 * (kg - 2); overflow++; }
                if (st < 0) st = 0;                    /* left edge of the triangle */
                if ((st + 15) / 16 * 16 == cs) {       /* first aligned zero chunk of its run */
                  m = l < 3 ? c & ~((1ULL << (16 * l + 16)) - 1) : 0;
                  if (m) en = 64 * kg + __builtin_ctzll(m) - 1;
                  else if (n1) en = 64 * (kg + 1) + __builtin_ctzll(n1) - 1;
                  else if (n2) en = 64 * (kg + 2) + __builtin_ctzll(n2) - 1;
                  else { en = 64 * (kg + 3) - 1; overflow++; }
                  if (en > len - 1) en = len - 1;
                  if (en - st + 1 >= TMIN) push(&tr[tid], row, st, (int32_t)(en - st + 1));
                }
              }
            }
          }
          p2 = p1; p1 = c;
          loc[k] = c ^ ((c >> 1) | (n1 << 63));
        }
      }
      memcpy(g + a0 + PAD, loc + PAD, cw * sizeof(uint64_t));
#pragma omp barrier
      if (tid == 0 && ((i0 - R0) / T) % 512 == 0)
        fprintf(stderr, "row %" PRId64 " of %" PRId64 " (%.1fs)\n", i0, S, omp_get_wtime() - t0);
    }
    free(loc);
  }
  for (int t = 0; t < nth; t++) for (size_t i = 0; i < tr[t].n; i++)
    push(&all, tr[t].v[i].row, tr[t].v[i].start, tr[t].v[i].len);
  qsort(all.v, all.n, sizeof(run_t), cmp_run);
  for (size_t i = 0; i < all.n; i++)
    printf("RUN %" PRId64 " %" PRId64 " %d\n", all.v[i].row, all.v[i].start, all.v[i].len);
  printf("DONE rows=%" PRId64 " runs=%zu overflow=%" PRId64 "\n", S, all.n, overflow);
  fprintf(stderr, "done: %zu runs, overflow %" PRId64 " (%.1fs)\n", all.n, overflow, omp_get_wtime() - t0);
  return overflow ? 4 : 0;
}
