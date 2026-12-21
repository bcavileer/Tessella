// One large gap V at index s on a background row; lists the failures b_n >= 2 at n >= s.
//
// Same update as dense.c. By val_spike (proofs/Tessella/Proofs/Dynamics/GilbreathSpike.lean)
// the failures sit at the returns of the spike to column 0: the n with the binary digits of s - 1
// among those of n - 1, where b_n is V minus the small part.
//
// Backgrounds: 0 fair coin bits, 1 all ones, 2 uniform on {0, 1, 2}, 3 uniform on {0..floor(c n)}.
// Usage: ./spike background s V N seed [c]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static uint64_t st = 88172645463325252ULL;
static uint64_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }

int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: %s background s V N seed [c]\n", argv[0]); return 2; }
  int bg = atoi(argv[1]); long s = atol(argv[2]), V = atol(argv[3]), N = atol(argv[4]);
  st += (uint64_t)atol(argv[5]); double c = argc > 6 ? atof(argv[6]) : 0;
  long *D = calloc(N + 2, sizeof(long));
  long first = -1, last = -1, count = 0; int before = 0;
  printf("failures (n:b_n):");
  for (long n = 1; n <= N; n++) {
    long a;
    if (n == s) a = V;
    else if (bg == 0) a = rnd() & 1;
    else if (bg == 1) a = 1;
    else if (bg == 2) a = rnd() % 3;
    else a = rnd() % ((long)(c * n) + 1);
    long prevOld = D[0], cur = a, m = n - 1; D[0] = a;
    for (long k = 0; k < m; k++) {
      long old = (k + 1 < m) ? D[k + 1] : 0;
      long nx = labs(prevOld - cur); D[k + 1] = nx; cur = nx; prevOld = old;
    }
    long b = D[n - 1];
    if (b >= 2) {
      if (n < s) before = 1;
      else {
        count++; if (first < 0) first = n; last = n;
        printf(" %ld:%ld%s", n, b, (((n - 1) & (s - 1)) == s - 1) ? "" : "*");
      }
    }
  }
  printf("\nbackground=%d s=%ld V=%ld: failures before s: %s; from s on: %ld, first %ld, last %ld\n",
         bg, s, V, before ? "yes" : "none", count, first, last);
  printf("(* marks a failure that is not at a return of the spike)\n");
  return 0;
}
