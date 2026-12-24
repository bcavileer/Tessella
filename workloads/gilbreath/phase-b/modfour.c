/* Zero runs in the parity triangle of the primes mod 4, graded by correlation order.

   Usage: modfour X R [--corr] [--random SEED] [--quiet]

   Row 0 of the census triangle is the word c, one bit per odd prime below X:
   c_n = 1 exactly when the (n+1)-st prime is 3 mod 4 (c_0 belongs to 3).  Row r+1 is
   the exclusive or of neighbours in row r, so row r at column j is the sum mod 2 of
   c_{j+k} over the k whose binary digits are a subset of r's (Lucas).  Row r is
   therefore a correlation of order 2^popcount(r) among the residues mod 4.

   The triangle of halved prime gaps has the same parity triangle shifted one row:
   row i of the half-gap triangle agrees mod 2 with row i+1 here.  So half-gap row i
   has correlation order 2^popcount(i+1), and the rows i = 2^m - 1 are the two-point
   rows, where a zero at column j says that the (j+1)-st and the (j+1+2^m)-st primes
   are congruent mod 4.  Both statements are proved in Lean, in
   proofs/Tessella/Proofs/Core/GilbreathModFour.lean (halfGap_parity and
   halfGap_parity_two_point).

   The census needs only one bit per prime: no gaps, and no bound on the largest gap.

   For each row it prints

       ROW i order ones width lead zrun orun zex oex

   where i is the half-gap row index (r - 1), order is popcount(r), ones is the number of
   ones in the row, width is its length S - r, lead is the run of zeros starting at column
   0, and zrun and orun are the longest runs of zeros and of ones anywhere in the row.  A
   run is cut at the right edge of the triangle.  Rows are then bucketed by order:

       BUCKET order rows maxzrun maxorun maxzex maxoex meanoex

   The excesses zex and oex are measured against the row's own density p = ones / width:
   independent bits of that density give a longest run of ones of about ln(width) / ln(1/p),
   and of zeros of about ln(width) / ln(1/(1-p)), and the excess is the observed run less
   that.  The density itself carries the known biases - row 0 holds the Chebyshev count,
   and half-gap row 0 the Lemke Oliver-Soundararajan bias in consecutive residues - so an
   excess over the matched density is what would be new.

   The runs of ones are the informative half.  Row r+1 is zero at column j exactly when
   row r is constant on {j, j+1}, so a zero run of length L in row r+1 is a constant run
   of length L+1 in row r, and

       zrun(r+1) = max(zrun(r), orun(r)) - 1

   holds exactly, away from the right edge.  The longest zero run at a depth is therefore
   fixed by the rows above it: the only new input at row r is orun(r), the longest run of
   ones, which is where the excess is measured.

   With --random SEED, row 0 is SEED-generated fair bits in place of the residues
   (same S), as a control.

   Build: gcc -O3 -march=native -fopenmp modfour.c -o modfour -lm */
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* One bit per odd prime below X, set when that prime is 3 mod 4; returns their number. */
static int64_t residues_mod_four(int64_t X, uint64_t **out) {
  int64_t lim = (int64_t)sqrt((double)X) + 1;
  char *small = calloc(lim + 1, 1);
  int64_t *bp = malloc(sizeof(int64_t) * (lim + 1));
  int64_t nb = 0;
  if (!small || !bp) { fprintf(stderr, "out of memory\n"); exit(2); }
  for (int64_t i = 2; i <= lim; i++)
    if (!small[i]) {
      if (i > 2) bp[nb++] = i;
      for (int64_t j = i * i; j <= lim; j += i) small[j] = 1;
    }

  int64_t cap = (int64_t)(1.3 * X / log((double)X)) + 1000;
  int64_t nwcap = (cap >> 6) + 2;
  uint64_t *a = calloc(nwcap, sizeof(uint64_t));
  char *seg = malloc(1 << 20);
  if (!a || !seg) { fprintf(stderr, "out of memory\n"); exit(2); }
  int64_t n = 0;
  const int64_t SEG = 1 << 20; /* odd numbers per segment */
  for (int64_t lo = 3; lo < X; lo += 2 * SEG) {
    int64_t cnt = SEG;
    if (lo + 2 * (cnt - 1) >= X) cnt = (X - lo + 1) / 2;
    memset(seg, 0, cnt);
    for (int64_t t = 0; t < nb; t++) {
      int64_t p = bp[t];
      if (p * p > lo + 2 * (cnt - 1)) break;
      int64_t s = p * p;
      if (s < lo) {
        s = ((lo + p - 1) / p) * p;
        if (!(s & 1)) s += p;
      }
      for (int64_t m = (s - lo) / 2; m < cnt; m += p) seg[m] = 1;
    }
    for (int64_t m = 0; m < cnt; m++)
      if (!seg[m]) {
        int64_t q = lo + 2 * m;
        if (n >= (nwcap << 6)) { fprintf(stderr, "prime count over estimate\n"); exit(2); }
        if ((q & 3) == 3) a[n >> 6] |= (uint64_t)1 << (n & 63);
        n++;
      }
  }
  free(seg);
  free(small);
  free(bp);
  *out = a;
  return n;
}

/* #{j < width : a_j != a_{j+r}}, the two-point count at index separation r. */
static int64_t disagreements(const uint64_t *a, int64_t width, int64_t r) {
  int64_t whole = r >> 6, nfull = width >> 6, rem = width & 63;
  int shift = (int)(r & 63);
  int64_t total = 0;
#pragma omp parallel for schedule(static) reduction(+ : total)
  for (int64_t i = 0; i <= nfull; i++) {
    if (i == nfull && !rem) continue;
    uint64_t lo = a[i + whole], hi = a[i + whole + 1];
    uint64_t shifted = shift ? ((lo >> shift) | (hi << (64 - shift))) : lo;
    uint64_t diff = a[i] ^ shifted;
    if (i == nfull) diff &= ((uint64_t)1 << rem) - 1;
    total += __builtin_popcountll(diff);
  }
  return total;
}

/* splitmix64, for the fair-bit control. */
static uint64_t sm64(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

/* Longest run of zero bits inside one word, boundaries included. */
static inline int zero_run_word(uint64_t w) {
  uint64_t x = ~w;
  int n = 0;
  while (x) {
    x &= x << 1;
    n++;
  }
  return n;
}

/* Set every bit from `width` on, so zero runs are cut at the right edge. */
static inline void mask_tail(uint64_t *a, int64_t width, int64_t nw) {
  int64_t last = width >> 6, bit = width & 63;
  if (last < nw) {
    a[last] |= bit ? ~(((uint64_t)1 << bit) - 1) : ~(uint64_t)0;
    for (int64_t i = last + 1; i < nw; i++) a[i] = ~(uint64_t)0;
  }
}

/* Clear every bit from `width` on, so padding never enters the exclusive or. */
static inline void clear_tail(uint64_t *a, int64_t width, int64_t nw) {
  int64_t last = width >> 6, bit = width & 63;
  if (last < nw) {
    a[last] &= bit ? (((uint64_t)1 << bit) - 1) : 0;
    for (int64_t i = last + 1; i < nw; i++) a[i] = 0;
  }
}

/* Run of zeros starting at column 0, cut at `width`. */
static inline int64_t lead_zeros(const uint64_t *a, int64_t width, int64_t nw) {
  int64_t lead = 0;
  for (int64_t i = 0; i < nw; i++) {
    if (a[i] == 0) {
      lead += 64;
      continue;
    }
    lead += __builtin_ctzll(a[i]);
    break;
  }
  return lead < width ? lead : width;
}

int main(int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: modfour X R [--corr] [--random SEED] [--quiet]\n");
    return 2;
  }
  int64_t X = strtoll(argv[1], NULL, 10);
  int64_t R = strtoll(argv[2], NULL, 10);
  uint64_t seed = 0;
  int random_row0 = 0, quiet = 0, corr = 0;
  for (int i = 3; i < argc; i++) {
    if (!strcmp(argv[i], "--random") && i + 1 < argc) {
      random_row0 = 1;
      seed = strtoull(argv[++i], NULL, 10);
    } else if (!strcmp(argv[i], "--quiet")) {
      quiet = 1;
    } else if (!strcmp(argv[i], "--corr")) {
      corr = 1;
    } else {
      fprintf(stderr, "unknown argument %s\n", argv[i]);
      return 2;
    }
  }
  if (X < 5 || R < 1) {
    fprintf(stderr, "need X >= 5 and R >= 1\n");
    return 2;
  }

  uint64_t *src = NULL;
  int64_t S = residues_mod_four(X, &src);
  if (S <= R) {
    fprintf(stderr, "triangle is shorter than R: S = %" PRId64 "\n", S);
    return 2;
  }
  int64_t nw = (S >> 6) + 1;
  /* Two guard words: the shifted read in `disagreements` runs one word past the row. */
  src = realloc(src, (nw + 2) * sizeof(uint64_t));
  if (!src) { fprintf(stderr, "out of memory\n"); exit(2); }
  if (random_row0) {
    uint64_t s = seed ? seed : 1;
    for (int64_t i = 0; i < nw; i++) src[i] = sm64(&s);
  }
  src[nw] = 0;
  src[nw + 1] = 0;
  uint64_t *dst = calloc(nw + 2, sizeof(uint64_t));
  if (!dst) { fprintf(stderr, "out of memory\n"); exit(2); }

  printf("# modfour x=%" PRId64 " rows=%" PRId64 " primes=%" PRId64 "%s\n", X, R, S,
         random_row0 ? " control=random" : "");
  clear_tail(src, S, nw);
  {
    /* Row 0 is the residue word itself: its density is the Chebyshev count. */
    int64_t ones = 0;
    for (int64_t i = 0; i < nw; i++) ones += __builtin_popcountll(src[i]);
    printf("# row0 ones=%" PRId64 " zeros=%" PRId64 " lead=%" PRId64 "\n", ones, S - ones,
           lead_zeros(src, S, nw));
  }

  if (corr) {
    /* The two-point correlation at every separation, not only the powers of two the
       triangle's order-1 rows reach. */
    for (int64_t r = 1; r <= R; r++) {
      int64_t width = S - r, ones = disagreements(src, width, r);
      printf("CORR %" PRId64 " %" PRId64 " %" PRId64 " %+.8f\n", r, ones, width,
             (double)ones / (double)width - 0.5);
    }
    free(src);
    free(dst);
    return 0;
  }

  /* Per-order accumulators; popcount(r) < 64. */
  int64_t brows[64] = {0}, bzrun[64] = {0}, borun[64] = {0};
  double bmax[64], bzmax[64], bsum[64];
  for (int i = 0; i < 64; i++) { bmax[i] = -1e9; bzmax[i] = -1e9; bsum[i] = 0.0; }

  for (int64_t r = 1; r <= R; r++) {
    int64_t width = S - r;
#pragma omp parallel for schedule(static)
    for (int64_t i = 0; i < nw; i++) {
      uint64_t cur = src[i], nxt = (i + 1 < nw) ? src[i + 1] : 0;
      dst[i] = cur ^ ((cur >> 1) | (nxt << 63));
    }
    uint64_t *t = src;
    src = dst;
    dst = t;
    clear_tail(src, width, nw); /* padding stays zero: it must not extend a run of ones */

    /* One pass for both polarities.  Above `width` the row reads as ones for the zero
       runs, so they are cut at the right edge, and as zeros for the runs of ones. */
    int64_t nfull = width >> 6, rem = width & 63;
    uint64_t high = rem ? ~(((uint64_t)1 << rem) - 1) : 0;
    int64_t ones = 0, zbest = 0, zrun = 0, obest = 0, orun = 0;
    for (int64_t i = 0; i <= nfull; i++) {
      if (i == nfull && !rem) break;
      uint64_t w = src[i], wz = (i == nfull) ? (w | high) : w;
      ones += __builtin_popcountll(w);
      if (wz == 0) {
        zrun += 64;
      } else {
        int lo = __builtin_ctzll(wz), inner = zero_run_word(wz);
        if (zrun + lo > zbest) zbest = zrun + lo;
        if (inner > zbest) zbest = inner;
        zrun = __builtin_clzll(wz);
      }
      if (zrun > zbest) zbest = zrun;
      if (w == ~(uint64_t)0) {
        orun += 64;
      } else {
        int lo = __builtin_ctzll(~w), inner = zero_run_word(~w);
        if (orun + lo > obest) obest = orun + lo;
        if (inner > obest) obest = inner;
        orun = __builtin_clzll(~w);
      }
      if (orun > obest) obest = orun;
    }
    int64_t lead = lead_zeros(src, width, nw);
    if (zbest > width) zbest = width;
    if (obest > width) obest = width;

    int order = __builtin_popcountll((uint64_t)r);
    double p = (double)ones / (double)width, lw = log((double)width);
    double oex = (p > 0.0 && p < 1.0) ? (double)obest - lw / log(1.0 / p) : 0.0;
    double zex = (p > 0.0 && p < 1.0) ? (double)zbest - lw / log(1.0 / (1.0 - p)) : 0.0;
    brows[order]++;
    if (zbest > bzrun[order]) bzrun[order] = zbest;
    if (obest > borun[order]) borun[order] = obest;
    if (zex > bzmax[order]) bzmax[order] = zex;
    if (oex > bmax[order]) bmax[order] = oex;
    bsum[order] += oex;

    if (!quiet)
      printf("ROW %" PRId64 " %d %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64
             " %+.3f %+.3f\n",
             r - 1, order, ones, width, lead, zbest, obest, zex, oex);
  }

  for (int o = 0; o < 64; o++)
    if (brows[o])
      printf("BUCKET %d %" PRId64 " %" PRId64 " %" PRId64 " %+.3f %+.3f %+.3f\n", o, brows[o],
             bzrun[o], borun[o], bzmax[o], bmax[o], bsum[o] / (double)brows[o]);

  free(src);
  free(dst);
  return 0;
}
