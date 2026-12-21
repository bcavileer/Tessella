// Small part of val_spike (GilbreathSpike.lean) at the spike's returns to column 0, divided by the
// depth, averaged over random backgrounds and grouped by dyadic depth.
//
// One huge value V at index s (1-based) on an i.i.d. background drawn from a finite distribution.
// At the n with the binary digits of s - 1 among those of n - 1, the left-diagonal entry is
// V - F with F the small part; the program prints the mean of F / (n - 1) per bin [2^k, 2^(k+1)).
//
// Usage: ./slope "v:w,v:w,..." s N seeds      e.g.  ./slope "0:0.5,1:0.5" 33 8192 8
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static uint64_t st = 0x9e3779b97f4a7c15ULL;
static uint64_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }

int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: %s \"v:w,...\" s N seeds\n", argv[0]); return 2; }
  long s = atol(argv[2]), N = atol(argv[3]); int seeds = atoi(argv[4]);
  long vals[16]; double w[16]; int nv = 0;
  char *spec = strdup(argv[1]);
  for (char *t = strtok(spec, ","); t && nv < 16; t = strtok(NULL, ","))
    if (sscanf(t, "%ld:%lf", &vals[nv], &w[nv]) == 2) nv++;
  if (nv == 0) { fprintf(stderr, "empty distribution\n"); return 2; }
  const long V = 1000000000000000L;
  double sumr[64] = {0}; long cntr[64] = {0};
  for (int sd = 0; sd < seeds; sd++) {
    st += 0x1234567ULL * (uint64_t)(sd + 1); for (int z = 0; z < 10; z++) rnd();
    long *D = calloc(N + 2, sizeof(long));
    for (long n = 1; n <= N; n++) {
      long a;
      if (n == s) a = V;
      else {
        double u = (double)(rnd() >> 11) * (1.0 / 9007199254740992.0), c = 0; int k = 0;
        for (; k < nv - 1; k++) { c += w[k]; if (u < c) break; }
        a = vals[k];
      }
      long prevOld = D[0], cur = a, m = n - 1; D[0] = a;
      for (long k = 0; k < m; k++) {
        long old = (k + 1 < m) ? D[k + 1] : 0;
        long nx = labs(prevOld - cur); D[k + 1] = nx; cur = nx; prevOld = old;
      }
      if (n > s && ((n - 1) & (s - 1)) == s - 1) {
        int b = 63 - __builtin_clzll((uint64_t)n);
        sumr[b] += (double)(V - D[n - 1]) / (double)(n - 1); cntr[b]++;
      }
    }
    free(D);
  }
  printf("%-28s s=%ld:", argv[1], s);
  for (int b = 0; b < 64; b++) if (cntr[b]) printf(" [2^%d] %.3f", b, sumr[b] / cntr[b]);
  printf("\n");
  free(spec);
  return 0;
}
