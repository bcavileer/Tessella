/* Monte Carlo for the Gilbreath constants c_i = E[apex of a depth-i triangle over
   i+1 iid Exp(1) inputs], for every depth i = 1..D.

   Each batch draws a row of W + D inputs and runs D difference steps in place. After
   step i the first W entries are depth-i apexes over overlapping windows; their mean
   is one batch estimate of c_i. Batches are independent, so the standard error comes
   from the spread of batch means and needs no model of the correlation along a row.

   gcc -O3 -march=native -fopenmp mc.c -o mc -lm
   ./mc D W batches seed [checkpoint]   -> lines "i mean stderr i*mean" for every i
   With a checkpoint file, the run adds to the sums stored there and rewrites it, so
   repeated runs accumulate. */
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static inline uint64_t splitmix(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static inline double expo(uint64_t *s) {
  double u = ((splitmix(s) >> 11) + 0.5) * 0x1.0p-53;  /* (0,1) */
  return -log(u);
}

int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: mc D W batches seed [checkpoint]\n"); return 1; }
  int D = atoi(argv[1]); long W = atol(argv[2]); long B = atol(argv[3]); uint64_t seed = strtoull(argv[4], 0, 10);
  const char *ck = argc > 5 ? argv[5] : NULL;
  double *S = calloc(D + 1, sizeof(double)), *Q = calloc(D + 1, sizeof(double)); long nb = 0;
  if (ck) {
    FILE *f = fopen(ck, "rb");
    if (f) {
      int d0; long w0;
      if (fread(&d0, sizeof d0, 1, f) != 1 || fread(&w0, sizeof w0, 1, f) != 1 || d0 != D || w0 != W) { fprintf(stderr, "checkpoint mismatch\n"); return 1; }
      if (fread(&nb, sizeof nb, 1, f) != 1 || fread(S, sizeof(double), D + 1, f) != (size_t)(D + 1) || fread(Q, sizeof(double), D + 1, f) != (size_t)(D + 1)) { fprintf(stderr, "bad checkpoint\n"); return 1; }
      fclose(f);
    }
  }
  long L = W + D;
#pragma omp parallel
  {
    double *x = malloc(sizeof(double) * L), *s = calloc(D + 1, sizeof(double)), *q = calloc(D + 1, sizeof(double));
#pragma omp for schedule(dynamic, 1)
    for (long b = 0; b < B; b++) {
      /* hash (seed, batch) so that batch streams do not overlap */
      uint64_t h = seed ^ 0x5851f42d4c957f2dULL; splitmix(&h); h ^= (uint64_t)(nb + b) * 0xd1342543de82ef95ULL;
      uint64_t st = splitmix(&h); st ^= splitmix(&h) << 1;
      for (long j = 0; j < L; j++) x[j] = expo(&st);
      for (int i = 1; i <= D; i++) {
        long len = L - i; double acc = 0;
        for (long j = 0; j < len; j++) x[j] = fabs(x[j] - x[j + 1]);
        for (long j = 0; j < W; j++) acc += x[j];
        double m = acc / W; s[i] += m; q[i] += m * m;
      }
    }
#pragma omp critical
    for (int i = 0; i <= D; i++) { S[i] += s[i]; Q[i] += q[i]; }
    free(x); free(s); free(q);
  }
  nb += B;
  if (ck) {
    char tmp[4096]; snprintf(tmp, sizeof tmp, "%s.tmp", ck);
    FILE *f = fopen(tmp, "wb"); fwrite(&D, sizeof D, 1, f); fwrite(&W, sizeof W, 1, f); fwrite(&nb, sizeof nb, 1, f);
    fwrite(S, sizeof(double), D + 1, f); fwrite(Q, sizeof(double), D + 1, f); fclose(f); rename(tmp, ck);
  }
  printf("# D %d W %ld batches %ld\n", D, W, nb);
  for (int i = 1; i <= D; i++) {
    double m = S[i] / nb, v = nb > 1 ? (Q[i] / nb - m * m) * nb / (nb - 1) : 0;
    printf("%d %.10g %.3g %.6g\n", i, m, sqrt(v > 0 ? v : 0) / sqrt((double)nb), i * m);
  }
  return 0;
}
