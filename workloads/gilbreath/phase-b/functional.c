/* Self-determining linear window functionals on the half-gap triangle.

   Usage: functional X R K M [--shuffle SEED] [--quiet]

   Row 0 is the halved gaps between consecutive odd primes below X, as values.  Row r+1
   is the absolute differences of neighbours in row r.

   A window functional of width K with weights c = (c_0 .. c_{K-1}) over Z/M sends a row
   x and an offset j to

       F_j(x) = sum_{i<K} c_i * x_{j+i}   (mod M)

   and is called *self-determining* when the value it takes on the next row is a function
   of the value it takes on this one: whenever two windows agree on F_j(x) they must agree
   on F_j(|D|x).  Equivalently there is a map g on Z/M with F_j(|D|x) = g(F_j(x)) for every
   window of every row examined.  A nonzero self-determining functional is a reduction of
   the row, coarser than the row itself, that is closed under the step - the property that
   makes parity useful, asked of a linear form instead of a cellwise map.

   This is the computational half of the no-go in
   proofs/Tessella/Proofs/Core/GilbreathLinearAvatar.lean, and it asks a different question
   from the Lean theorem, not the same one weaker.  The Lean theorem assumes the weight's
   contribution is determined by the *residues of the two inputs* and concludes it is
   2-torsion; the hypothesis quantifies over all pairs, so it is unconditional but does not
   see that real entries are bounded by the largest halved gap.  The probe assumes only
   that the *window functional's own value* determines its successor, and tests it on the
   real triangle, where the entries are what they are.  Neither implies the other: a
   functional can be self-determining on a bounded set of entries without being
   residue-determined on all pairs.

   For each K and each weight vector c in {0..M-1}^K, the probe tracks a partial map
   g : Z/M -> Z/M and retires c at the first window where g disagrees with itself.  The
   all-zero weight survives vacuously and is reported as DEGENERATE.  Any multiple of a
   survivor by a unit is again a survivor, so survivors come in classes.

   It prints, for each width,

       WIDTH K candidates survivors degenerate
       SURVIVOR K c_0,..,c_{K-1} g_0,..,g_{M-1} windows

   where windows is the number of (row, offset) pairs the survivor was tested on and g_v is
   the value forced for F = v, or "-" where v never occurred.  A survivor tested on few
   windows has been checked weakly; the count is printed so that can be seen.

   With --shuffle SEED, row 0 is a SEED-shuffled permutation of the same halved gaps, as a
   control: the same multiset of values, no arithmetic order.  A functional that survives
   on the primes and not on the control is the interesting case; one that survives on both
   is a fact about the value distribution.

   With --row v0,v1,.. the given values are row 0 and X is ignored.  This is how the probe
   is checked against rows whose survivors are known by hand: a constant row, for instance,
   has every functional self-determining, since every row below it is zero.

   With --head only the window at offset 0 is tested, one constraint per row instead of one
   per column.  This is the restriction Gilbreath's conjecture is about - the heads of the
   rows - and it is the slack version of the test: a sliding window produces thousands of
   constraints per row and dies to pigeonhole almost at once, whereas the head produces one,
   so a weight can live for many rows before two rows share a value of F and disagree on its
   successor.  How long one lives on the primes against how long it lives on --shuffle is
   then a statistic about the head dynamics rather than about counting.

   Build: gcc -O3 -march=native functional.c -o functional -lm */
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define UNSET 255

/* Halved gaps between consecutive odd primes below X; returns their number. */
static int64_t half_gaps(int64_t X, uint16_t **out) {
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
  uint16_t *g = malloc(sizeof(uint16_t) * cap);
  char *seg = malloc(1 << 20);
  if (!g || !seg) { fprintf(stderr, "out of memory\n"); exit(2); }
  int64_t n = 0, prev = 0;
  const int64_t SEG = 1 << 20;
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
        if (prev) {
          int64_t h = (q - prev) / 2;
          if (h > 65535) { fprintf(stderr, "halved gap over 65535\n"); exit(2); }
          if (n >= cap) { fprintf(stderr, "prime count over estimate\n"); exit(2); }
          g[n++] = (uint16_t)h;
        }
        prev = q;
      }
  }
  free(seg);
  free(small);
  free(bp);
  *out = g;
  return n;
}

static uint64_t rng_state;
static uint64_t rng_next(void) {
  rng_state ^= rng_state << 13;
  rng_state ^= rng_state >> 7;
  rng_state ^= rng_state << 17;
  return rng_state;
}

int main(int argc, char **argv) {
  if (argc < 5) {
    fprintf(stderr, "usage: %s X R K M [--shuffle SEED] [--quiet]\n", argv[0]);
    return 1;
  }
  int64_t X = strtoll(argv[1], NULL, 10);
  int64_t R = strtoll(argv[2], NULL, 10);
  int K = atoi(argv[3]);
  int M = atoi(argv[4]);
  uint64_t seed = 0;
  int shuffle = 0, quiet = 0, head = 0;
  const char *rowspec = NULL;
  for (int i = 5; i < argc; i++) {
    if (!strcmp(argv[i], "--shuffle") && i + 1 < argc) {
      shuffle = 1;
      seed = strtoull(argv[++i], NULL, 10);
    } else if (!strcmp(argv[i], "--row") && i + 1 < argc) {
      rowspec = argv[++i];
    } else if (!strcmp(argv[i], "--head")) {
      head = 1;
    } else if (!strcmp(argv[i], "--quiet")) {
      quiet = 1;
    } else {
      fprintf(stderr, "unknown argument %s\n", argv[i]);
      return 1;
    }
  }
  if (K < 1 || K > 6) { fprintf(stderr, "K must be 1..6\n"); return 1; }
  if (M < 2 || M > 16) { fprintf(stderr, "M must be 2..16\n"); return 1; }

  uint16_t *row;
  int64_t S;
  if (rowspec) {
    int64_t cap = 1;
    for (const char *p = rowspec; *p; p++) if (*p == ',') cap++;
    row = malloc(sizeof(uint16_t) * (size_t)cap);
    if (!row) { fprintf(stderr, "out of memory\n"); exit(2); }
    S = 0;
    for (const char *p = rowspec; *p;) {
      char *end;
      long v = strtol(p, &end, 10);
      if (end == p || v < 0 || v > 65535) { fprintf(stderr, "bad --row value\n"); return 1; }
      row[S++] = (uint16_t)v;
      p = (*end == ',') ? end + 1 : end;
    }
  } else {
    S = half_gaps(X, &row);
  }
  if (S < K + 2) { fprintf(stderr, "too few entries\n"); return 1; }
  if (shuffle) {
    rng_state = seed ? seed : 1;
    for (int64_t i = S - 1; i > 0; i--) {
      int64_t j = (int64_t)(rng_next() % (uint64_t)(i + 1));
      uint16_t t = row[i];
      row[i] = row[j];
      row[j] = t;
    }
  }
  if (!quiet) printf("INPUT X=%" PRId64 " entries=%" PRId64 " rows=%" PRId64 " K=%d M=%d%s%s\n",
                     rowspec ? (int64_t)0 : X, S, R, K, M, shuffle ? " shuffled" : "",
                     rowspec ? " given" : (head ? " head" : ""));

  int64_t ncand = 1;
  for (int i = 0; i < K; i++) ncand *= M;
  unsigned char *alive = malloc((size_t)ncand);
  unsigned char *gmap = malloc((size_t)ncand * (size_t)M);
  int64_t *tested = calloc((size_t)ncand, sizeof(int64_t));
  if (!alive || !gmap || !tested) { fprintf(stderr, "out of memory\n"); exit(2); }
  memset(alive, 1, (size_t)ncand);
  memset(gmap, UNSET, (size_t)ncand * (size_t)M);

  /* Weight digits, least significant first: candidate t has c_i = (t / M^i) % M. */
  int *c = malloc(sizeof(int) * K);
  uint16_t *next = malloc(sizeof(uint16_t) * S);
  if (!c || !next) { fprintf(stderr, "out of memory\n"); exit(2); }

  /* Survivors are compacted after each row: most weights die in the first few windows of
     the first row, and the sweep is otherwise dominated by rescanning the dead. */
  int64_t *live = malloc(sizeof(int64_t) * (size_t)ncand);
  if (!live) { fprintf(stderr, "out of memory\n"); exit(2); }
  int64_t nlive = ncand;
  for (int64_t t = 0; t < ncand; t++) live[t] = t;

  int64_t width = S;
  for (int64_t r = 0; r < R && width >= K + 1; r++) {
    for (int64_t j = 0; j + 1 < width; j++)
      next[j] = row[j] > row[j + 1] ? (uint16_t)(row[j] - row[j + 1])
                                    : (uint16_t)(row[j + 1] - row[j]);
    int64_t nwin = head ? 1 : width - K; /* offsets valid in both rows: 0 .. width-1-K */
    for (int64_t u = 0; u < nlive; u++) {
      int64_t t = live[u];
      int64_t q = t;
      for (int i = 0; i < K; i++) { c[i] = (int)(q % M); q /= M; }
      unsigned char *g = gmap + (size_t)t * (size_t)M;
      for (int64_t j = 0; j < nwin; j++) {
        int v = 0, w = 0;
        for (int i = 0; i < K; i++) {
          v += c[i] * (int)(row[j + i] % M);
          w += c[i] * (int)(next[j + i] % M);
        }
        v %= M;
        w %= M;
        if (g[v] == UNSET) {
          g[v] = (unsigned char)w;
        } else if (g[v] != (unsigned char)w) {
          alive[t] = 0;
          break;
        }
        tested[t]++;
      }
    }
    int64_t keep = 0;
    for (int64_t u = 0; u < nlive; u++)
      if (alive[live[u]]) live[keep++] = live[u];
    nlive = keep;
    memcpy(row, next, sizeof(uint16_t) * (size_t)(width - 1));
    width--;
  }

  /* How long the best of the retired weights lasted, so a sweep with no survivor can be
     read: a test everything fails in two windows says less than one some weight survives
     thousands of windows of. */
  int64_t bestdead = -1, bestwin = -1;
  for (int64_t t = 0; t < ncand; t++) {
    if (alive[t] || tested[t] <= bestwin) continue;
    int64_t q = t;
    int nz = 0;
    for (int i = 0; i < K; i++) { if (q % M) nz = 1; q /= M; }
    if (!nz) continue;
    bestdead = t;
    bestwin = tested[t];
  }
  if (bestdead >= 0) {
    int64_t q = bestdead;
    printf("LONGEST %d ", K);
    for (int i = 0; i < K; i++) { printf("%s%d", i ? "," : "", (int)(q % M)); q /= M; }
    printf(" %" PRId64 "\n", bestwin);
  }

  int64_t nsurv = 0, ndeg = 0;
  for (int64_t t = 0; t < ncand; t++) {
    if (!alive[t]) continue;
    int64_t q = t;
    int nz = 0;
    for (int i = 0; i < K; i++) { c[i] = (int)(q % M); q /= M; if (c[i]) nz = 1; }
    if (!nz) { ndeg++; continue; }
    nsurv++;
    printf("SURVIVOR %d ", K);
    for (int i = 0; i < K; i++) printf("%s%d", i ? "," : "", c[i]);
    printf(" ");
    unsigned char *g = gmap + (size_t)t * (size_t)M;
    for (int i = 0; i < M; i++) {
      if (i) printf(",");
      if (g[i] == UNSET) printf("-"); else printf("%d", g[i]);
    }
    printf(" %" PRId64 "\n", tested[t]);
  }
  printf("WIDTH %d %" PRId64 " %" PRId64 " %" PRId64 "\n", K, ncand, nsurv, ndeg);

  free(live);
  free(c);
  free(next);
  free(tested);
  free(gmap);
  free(alive);
  free(row);
  return 0;
}
