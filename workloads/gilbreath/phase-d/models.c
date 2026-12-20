// Phase D3: the Gilbreath triangle over halved gaps of the primes and of random prime models.
//
// Sources of "primes" below X (the top row is a_n = (q_{n+1} - q_n) / 2 over the odd ones):
//   primes      the primes (sieve)
//   cramer      3, then each odd n >= 5 independently with probability min(1, 2 / ln n)
//               (Cramér's model restricted to odd n, so every gap is even)
//   granville z 3, 5, ..., the primes <= z, then each n > z coprime to every prime <= z,
//               independently with probability min(1, prod_{p <= z} p / (p - 1) / ln n)
//               (Granville's model; it has the Hardy-Littlewood correlations for the primes
//               up to z, such as gaps of 6 being commoner than gaps of 2 or 4)
//
// Over rows 0..R-1 of the triangle on the s half-gaps (row i has s - i entries):
//   H        largest half-gap; odd share and share divisible by 3
//   Z        longest zero run in any row, and its row
//   B        longest maximal {0, d} stretch (d >= 2) that contains a d, and its row
//   D        collapse row: first row whose entries are all <= 1 (R if none)
//   head     largest entry in column 0 over rows 1..R-1; Gilbreath for the model's first s
//            half-gaps fails exactly when some head is >= 2 (rows past D stay <= 1)
//   failRow  first row whose column-0 entry is >= 2 (-1 if none)
//
// Build: gcc -O3 -march=native models.c -o models -lm
// Run:   ./models source param X R seed
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

static inline uint64_t splitmix(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static inline double unit(uint64_t *s) { return (splitmix(s) >> 11) * (1.0 / 9007199254740992.0); }

static int isprime_small(int64_t n) {
  if (n < 2) return 0;
  for (int64_t d = 2; d * d <= n; d++) if (n % d == 0) return 0;
  return 1;
}

int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: models source param X R seed\n"); return 1; }
  const char *src = argv[1]; int z = atoi(argv[2]); int64_t X = atoll(argv[3]);
  int R = atoi(argv[4]); uint64_t h0 = strtoull(argv[5], 0, 10) ^ 0x5851f42d4c957f2dULL, st = splitmix(&h0);  // hashed start, so seeds are not shifts of one stream
  int64_t cap = X / 4 + 1024; uint16_t *a = malloc(sizeof(uint16_t) * cap); int64_t s = 0;
  int64_t prev = 3;
  if (!strcmp(src, "primes")) {
    // odd sieve: bit k stands for 2k + 1
    int64_t m = X / 2 + 1; uint8_t *comp = calloc(m / 8 + 1, 1);
    for (int64_t k = 1; (2 * k + 1) * (2 * k + 1) < X; k++)
      if (!(comp[k >> 3] >> (k & 7) & 1))
        for (int64_t j = (2 * k + 1) * (2 * k + 1) / 2; j < m; j += 2 * k + 1) comp[j >> 3] |= 1 << (j & 7);
    for (int64_t k = 2; 2 * k + 1 < X; k++)
      if (!(comp[k >> 3] >> (k & 7) & 1)) { int64_t q = 2 * k + 1; a[s++] = (q - prev) / 2; prev = q; }
    free(comp);
  } else {
    int gran = !strcmp(src, "granville");
    double boost = 2.0; int ps[64], np = 0;
    if (gran) { boost = 1.0; for (int p = 2; p <= z; p++) if (isprime_small(p)) { ps[np++] = p; boost *= (double)p / (p - 1); } }
    for (int64_t n = 5; n < X; n += 2) {
      int keep;
      if (gran && n <= z) keep = isprime_small(n);
      else {
        if (gran) { keep = 1; for (int i = 0; i < np; i++) if (n % ps[i] == 0) { keep = 0; break; } if (!keep) continue; }
        double pr = boost / log((double)n); keep = unit(&st) < (pr < 1 ? pr : 1);
      }
      if (keep) { int64_t g = (n - prev) / 2; if (g > 65535) { fprintf(stderr, "gap overflow\n"); return 1; } a[s++] = g; prev = n; }
    }
  }
  int64_t H = 0, odd = 0, div3 = 0;
  for (int64_t j = 0; j < s; j++) { if (a[j] > H) H = a[j]; odd += a[j] & 1; div3 += a[j] % 3 == 0; }
  int64_t Z = 0, Zrow = -1, B = 0, Brow = -1, Bd = 0, head = 0, failRow = -1, D = R;
  for (int i = 0; i < R && i < s; i++) {
    int64_t n = s - i, run = 0, mx = 0;
    int64_t cur = 0, curd = 0, tz = 0;
    for (int64_t j = 0; j < n; j++) {
      int v = a[j];
      if (v > mx) mx = v;
      run = v ? 0 : run + 1; if (run > Z) { Z = run; Zrow = i; }
      if (v == 0) { cur++; tz++; }
      else if (v == 1) { if (curd >= 2 && cur > B) { B = cur; Brow = i; Bd = curd; } cur = 0; curd = 0; tz = 0; }
      else if (curd == 0 || curd == v) { curd = v; cur++; tz = 0; }
      else { if (curd >= 2 && cur > B) { B = cur; Brow = i; Bd = curd; } cur = tz + 1; curd = v; tz = 0; }
    }
    if (curd >= 2 && cur > B) { B = cur; Brow = i; Bd = curd; }
    if (i >= 1 && a[0] > head) head = a[0];
    if (i >= 1 && a[0] >= 2 && failRow < 0) failRow = i;
    if (mx <= 1 && D == R) D = i;
    for (int64_t j = 0; j + 1 < n; j++) { int d = (int)a[j] - (int)a[j + 1]; a[j] = d < 0 ? -d : d; }
  }
  printf("%s z=%d X=%lld R=%d seed=%s s=%lld H=%lld odd=%.4f div3=%.4f Z=%lld@%lld B=%lld@%lld(d=%lld) D=%lld head=%lld failRow=%lld\n",
         src, z, (long long)X, R, argv[5], (long long)s, (long long)H, (double)odd / s, (double)div3 / s,
         (long long)Z, (long long)Zrow, (long long)B, (long long)Brow, (long long)Bd, (long long)D, (long long)head, (long long)failRow);
  return 0;
}
