// Full antidiagonal sums sigma_n for the halved prime gaps, at sampled n (exact, no truncation).
// sigma_n = sum_{k=0}^{n-1} T(k, n-1-k), where T is the Gilbreath array of b_0..b_{n-1},
// b_i = (p_{i+1} - p_i)/2 over the odd primes. Perez Ibarra and Flores Rodriguez report
// sigma_n / n between 0.48 and 0.51 at seven sampled n below 10^9 (arXiv 2612.17568).
//
// Rows 0..K-1 are kept as 16-bit entries. Once a whole row is 0/1, later rows are computed as
// bitsets (|x - y| = x xor y on {0, 1}), so the cost is about n^2/128 word operations.
//
// Build: gcc -O3 -march=native sigma.c -o sigma -lm
// Run:   ./sigma n1 n2 ...      (each n is a number of half-gaps)
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

static uint16_t *gaps(int64_t n) {
  // sieve far enough for n+1 odd primes
  int64_t X = 64;
  for (;;) {
    char *c = calloc(X, 1); int64_t cnt = 0;
    for (int64_t i = 2; i * i < X; i++) if (!c[i]) for (int64_t j = i * i; j < X; j += i) c[j] = 1;
    for (int64_t i = 3; i < X; i++) if (!c[i]) cnt++;
    if (cnt >= n + 1) {
      uint16_t *b = malloc(sizeof(uint16_t) * n); int64_t prev = 0, k = 0;
      for (int64_t i = 3; i < X && k < n; i++) if (!c[i]) { if (prev) b[k++] = (uint16_t)((i - prev) / 2); prev = i; }
      free(c); return b;
    }
    free(c); X *= 2;
  }
}

int main(int argc, char **argv) {
  for (int a = 1; a < argc; a++) {
    int64_t n = atoll(argv[a]);
    uint16_t *b = gaps(n);
    uint16_t *r = malloc(sizeof(uint16_t) * n); memcpy(r, b, sizeof(uint16_t) * n);
    int64_t sigma = 0, len = n, k = 0, ones = 0, deep = -1;
    // 16-bit phase
    for (;; k++) {
      sigma += r[n - 1 - k];               // T(k, n-1-k): row k has columns 0..n-1-k
      int big = 0; for (int64_t c = 0; c < len; c++) big |= r[c] > 1;
      if (!big || len == 1) break;
      for (int64_t c = 0; c + 1 < len; c++) { int x = r[c], y = r[c + 1]; r[c] = (uint16_t)(x > y ? x - y : y - x); }
      len--;
    }
    // bit phase: row k is all 0/1 on columns 0..len-1 (len = n - k)
    if (len > 1) {
      deep = k;
      int64_t nw = (len + 63) / 64;
      uint64_t *w = calloc(nw + 1, sizeof(uint64_t));
      for (int64_t c = 0; c < len; c++) if (r[c]) w[c >> 6] |= 1ULL << (c & 63);
      for (int64_t kk = k + 1; kk < n; kk++) {
        // next row: w[c] ^= w[c+1]
        int64_t L = n - kk;                // new length
        int64_t nwn = (L + 63) / 64;
        for (int64_t i = 0; i < nwn; i++) w[i] ^= (w[i] >> 1) | (w[i + 1] << 63);
        if (L % 64) w[nwn - 1] &= (1ULL << (L % 64)) - 1;
        w[nwn] = 0;
        int64_t c = n - 1 - kk;            // column of T(kk, n-1-kk)
        int bit = (int)(w[c >> 6] >> (c & 63) & 1);
        sigma += bit; ones += bit;
      }
      free(w);
    }
    printf("n %lld sigma %lld sigma/n %.5f bitRowsFrom %lld onesInBitPart %lld\n",
           (long long)n, (long long)sigma, (double)sigma / n, (long long)deep, (long long)ones);
    fflush(stdout);
    free(b); free(r);
  }
  return 0;
}
