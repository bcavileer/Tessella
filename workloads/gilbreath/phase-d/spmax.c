// Exact maximum of the small part (smallPart in GilbreathSpike.lean) over all 0/1 backgrounds.
//
// A row of length T + 1 holds the spike at column s and background bits elsewhere. The small part
// starts from the bits with 0 at s and takes the absolute difference of the two entries above when
// they lie on the same side of the Pascal skeleton, their sum otherwise. Every entry at depth i
// depends on i + 1 columns only, so for each depth i <= T the printed maximum over s, backgrounds
// and columns j with j <= s <= j + i is exact.
//
// Usage: ./spmax T        (T = 23 takes seconds on 20 threads, T = 27 about 3 minutes)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s T\n", argv[0]); return 2; }
  int T = atoi(argv[1]);
  if (T < 1 || T > 40) { fprintf(stderr, "T must be in 1..40\n"); return 2; }
  long best[64]; memset(best, 0, sizeof best);
  for (int s = 0; s <= T; s++) {
    long total = 1L << T;
    #pragma omp parallel
    {
      long lb[64]; memset(lb, 0, sizeof lb);
      long F[64]; int sk[64];
      #pragma omp for schedule(dynamic, 4096)
      for (long m = 0; m < total; m++) {
        int b = 0;
        for (int j = 0; j <= T; j++) {
          if (j == s) { F[j] = 0; sk[j] = 1; }
          else { F[j] = (m >> b) & 1; b++; sk[j] = 0; }
        }
        for (int i = 0; i <= T; i++) {
          int len = T + 1 - i;
          for (int j = 0; j < len; j++)
            if (j <= s && s <= j + i && F[j] > lb[i]) lb[i] = F[j];
          for (int j = 0; j < len - 1; j++) {
            long x = F[j], y = F[j + 1];
            F[j] = (sk[j] == sk[j + 1]) ? labs(x - y) : x + y;
            sk[j] ^= sk[j + 1];
          }
        }
      }
      #pragma omp critical
      for (int i = 0; i <= T; i++) if (lb[i] > best[i]) best[i] = lb[i];
    }
  }
  printf("# depth  max_small_part  ratio\n");
  for (int i = 1; i <= T; i++) printf("%d %ld %.3f\n", i, best[i], (double)best[i] / i);
  return 0;
}
