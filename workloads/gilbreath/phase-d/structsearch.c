// Structured search for large small parts: depth D, spike at column k (a multiple of q), and a
// 0/1 background with ones only at cq - 1, cq, cq + 1. Simulated annealing on those bits, with
// objective F(D, 0), the small part at depth D and column 0 (as in family.c). OpenMP over
// restarts; restart r is seeded by r, so a run is reproducible. Prints the best background, which
// family.c re-evaluates independently.
//
// Usage: ./structsearch D q restarts iterations [k]
//   ./structsearch 2016 32 40 31496     # F = 6450, ratio 3.1994
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
static long evalF(int D, int k, const unsigned char *bg, long *F, unsigned char *sk) {
  for (int j = 0; j <= D; j++) { F[j] = bg[j]; sk[j] = 0; }
  sk[k] = 1; F[k] = 0;
  for (int i = 0; i < D; i++)
    for (int j = 0; j < D - i; j++) {
      long x = F[j], y = F[j + 1];
      F[j] = (sk[j] == sk[j + 1]) ? labs(x - y) : x + y;
      sk[j] ^= sk[j + 1];
    }
  return F[0];
}
int main(int argc, char **argv) {
  int D = atoi(argv[1]), q = atoi(argv[2]), restarts = atoi(argv[3]), iters = atoi(argv[4]);
  int kfix = argc > 5 ? atoi(argv[5]) : -1;
  long gbest = -1; int gk = 0; unsigned char *gbg = calloc(D + 1, 1);
  #pragma omp parallel for schedule(dynamic)
  for (int r = 0; r < restarts; r++) {
    uint64_t st = 0x9E3779B97F4A7C15ull * (r + 1);
    #define RND() (st ^= st << 13, st ^= st >> 7, st ^= st << 17, st)
    long *F = malloc(sizeof(long) * (D + 1)); unsigned char *sk = malloc(D + 1);
    unsigned char *bg = calloc(D + 1, 1), *best = calloc(D + 1, 1);
    int *pos = malloc(sizeof(int) * 3 * (D / q + 2)); int np = 0;
    for (int c = 1; c * q - 1 <= D; c++)
      for (int d = -1; d <= 1; d++) { int p = c * q + d; if (p >= 0 && p <= D) pos[np++] = p; }
    int k = kfix >= 0 ? kfix : q * (1 + (int)(RND() % (uint64_t)(D / q / 2 + 1)));
    for (int a = 0; a < np; a++) bg[pos[a]] = (RND() % 4) == 0;
    long cur = evalF(D, k, bg, F, sk), bst = cur; memcpy(best, bg, D + 1);
    double T0 = 0.05 * D;
    for (int it = 0; it < iters; it++) {
      double T = T0 * (1.0 - (double)it / iters) + 1e-9;
      int a = RND() % (uint64_t)np, b = -1;
      if (pos[a] == k) continue;
      bg[pos[a]] ^= 1;
      if (RND() % 3 == 0) { b = RND() % (uint64_t)np; if (pos[b] == k || b == a) b = -1; else bg[pos[b]] ^= 1; }
      long v = evalF(D, k, bg, F, sk);
      if (v >= cur || exp((v - cur) / T) * 4294967296.0 > (double)(RND() & 0xffffffffu)) {
        cur = v; if (v > bst) { bst = v; memcpy(best, bg, D + 1); }
      } else { bg[pos[a]] ^= 1; if (b >= 0) bg[pos[b]] ^= 1; }
    }
    #pragma omp critical
    if (bst > gbest) { gbest = bst; gk = k; memcpy(gbg, best, D + 1); }
    free(F); free(sk); free(bg); free(best); free(pos);
  }
  printf("D=%d q=%d best F=%ld ratio=%.4f k=%d ones:", D, q, gbest, (double)gbest / D, gk);
  for (int j = 0; j <= D; j++) if (gbg[j] && j != gk) printf(" %d", j);
  printf("\n");
  return 0;
}
