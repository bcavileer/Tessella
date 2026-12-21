// How large can the small part of val_spike get on a 0/1 background?
//
// For a 0/1 row with one huge entry V at column s, the small part is V - val on the Pascal
// skeleton (C(i, s - j) odd) and val elsewhere (GilbreathSpike.lean). Starting from random rows,
// a hill climb flips background bits to maximise the small part minus the depth, over the region
// j <= s <= i + j of the first N rows.
//
// Usage: ./smallpart N trials seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static uint64_t st = 1;
static uint64_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }

static long score(const int *bg, int s, int N, long *row, long *where) {
  const long V = 1000000000000000L; long best = -1000000;
  for (int t = 0; t < N; t++) row[t] = (t == s) ? V : bg[t];
  for (int i = 0; i < N; i++) {
    int len = N - i;
    for (int j = 0; j < len; j++)
      if (j <= s && s <= i + j) {
        int k = s - j; long F = ((k & i) == k) ? V - row[j] : row[j];
        if (F - i > best) { best = F - i; *where = i; }
      }
    for (int j = 0; j < len - 1; j++) row[j] = labs(row[j] - row[j + 1]);
  }
  return best;
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: %s N trials seed\n", argv[0]); return 2; }
  int N = atoi(argv[1]), trials = atoi(argv[2]); st += (uint64_t)atol(argv[3]);
  int *bg = malloc(sizeof(int) * N); long *row = malloc(sizeof(long) * N); long w = 0, global = -1000000;
  for (int trial = 0; trial < trials; trial++) {
    int s = 1 + (int)(rnd() % (uint64_t)(N / 4)); double p = (double)(rnd() % 100) / 100.0;
    for (int t = 0; t < N; t++) bg[t] = (double)(rnd() % 1000) < p * 1000;
    long cur = score(bg, s, N, row, &w);
    for (int it = 0; it < 3000; it++) {
      int t = (int)(rnd() % (uint64_t)N); bg[t] ^= 1;
      long sc = score(bg, s, N, row, &w);
      if (sc >= cur) cur = sc; else bg[t] ^= 1;
    }
    if (cur > global) global = cur;
    printf("trial %d s=%d p=%.2f: max small part - depth = %ld\n", trial, s, p, cur);
  }
  printf("overall max small part - depth: %ld\n", global);
  return 0;
}
