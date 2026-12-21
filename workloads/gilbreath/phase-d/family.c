// Small part at column 0 for one spike over a sparse 0/1 background.
//
// The spike sits at column k; the background has ones at the listed columns and zeros elsewhere.
// Prints F(D, 0), the small part at depth D and column 0, and F(D, 0) / D.
//
// Usage: ./family D k c1 c2 ...
//   ./family 3072 1024 1025 2047 2048 3071 3072     # 3k family: F = 5k - 4 log2 k = 5080
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: %s D k c1 c2 ...\n", argv[0]); return 2; }
  int D = atoi(argv[1]), k = atoi(argv[2]);
  if (D < 1 || k < 0 || k > D) { fprintf(stderr, "need 0 <= k <= D, D >= 1\n"); return 2; }
  long *F = calloc(D + 1, sizeof(long)); int *sk = calloc(D + 1, sizeof(int));
  sk[k] = 1;
  for (int a = 3; a < argc; a++) {
    int c = atoi(argv[a]);
    if (c < 0 || c > D || c == k) { fprintf(stderr, "bad column %d\n", c); return 2; }
    F[c] = 1;
  }
  for (int i = 0; i < D; i++)
    for (int j = 0; j < D - i; j++) {
      long x = F[j], y = F[j + 1];
      F[j] = (sk[j] == sk[j + 1]) ? labs(x - y) : x + y;
      sk[j] ^= sk[j + 1];
    }
  printf("D=%d k=%d F(D,0)=%ld ratio=%.4f\n", D, k, F[0], (double)F[0] / D);
  return 0;
}
