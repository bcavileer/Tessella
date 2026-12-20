// Witness search for M = 2 (entries in {0, ..., 4}).
//
// Phase 1: parity bits p_0 .. p_{N-1} such that every row of the parity triangle has an odd
// entry in every window of L (so no row holds L zeros in a row, and no window of length >= L
// is valued in {0, d} for even d), and the bottom entry is even.
// Phase 2: values v_j = p_j + 2 * (something) in a segment [0, W), keeping parities, chosen to
// push an entry >= 2 as deep as possible while no row holds K entries in a row from {0, 3}.
// Outside the segment v_j = p_j.
//
// Output: three lines of hex (bit j of the number = plane bit of entry j):
//   P0 = parity, P1 = "value has the 2 bit" (for odd values: 3), P2 = "value is 4" (even only).
// Usage: ./search4 N L K seed W maxRows > out.txt
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int N, L, K, W, R;
static int NW;
static uint64_t *rowbuf, *tmp, *acc, *t2;
static unsigned char *p;

static uint64_t rng = 88172645463325252ULL;
static uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static void shr(const uint64_t *a, uint64_t *b, int s) { // b = a >> s
  int ws = s / 64, bs = s % 64;
  for (int i = 0; i < NW; i++) {
    uint64_t lo = (i + ws < NW) ? a[i + ws] : 0, hi = (i + ws + 1 < NW) ? a[i + ws + 1] : 0;
    b[i] = bs ? (lo >> bs) | (hi << (64 - bs)) : lo;
  }
}
static void maskn(uint64_t *a, int n) { // keep bits < n
  for (int i = 0; i < NW; i++) {
    int lo = i * 64;
    if (lo >= n) a[i] = 0;
    else if (lo + 64 > n) a[i] &= (n - lo == 64) ? ~0ULL : ((1ULL << (n - lo)) - 1);
  }
}

// violations: number of (row, window start) with L zeros; records one random violation
static long vcount; static int vi, vc;
static long eval_parity(void) {
  memset(rowbuf, 0, NW * 8);
  for (int j = 0; j < N; j++) if (p[j]) rowbuf[j / 64] |= 1ULL << (j % 64);
  long viol = 0; int seen = 0;
  for (int i = 0; i + L <= N; i++) {
    int n = N - i;
    // acc = OR_{h < L} row >> h
    memcpy(acc, rowbuf, NW * 8);
    int have = 1;
    while (have * 2 <= L) { shr(acc, tmp, have); for (int k = 0; k < NW; k++) acc[k] |= tmp[k]; have *= 2; }
    if (have < L) { // add the rest: acc |= (OR_{h < L-have} row >> h) >> have, approximate by shifts of acc
      shr(acc, tmp, L - have); for (int k = 0; k < NW; k++) acc[k] |= tmp[k];
    }
    int m = n - L + 1; // window starts 0..m-1
    for (int k = 0; k * 64 < m; k++) {
      uint64_t z = ~acc[k];
      if ((k + 1) * 64 > m) z &= (1ULL << (m - k * 64)) - 1;
      while (z) {
        int b = __builtin_ctzll(z); z &= z - 1; viol++; seen++;
        if (xr() % seen == 0) { vi = i; vc = k * 64 + b; }
      }
    }
    // next row: row ^ (row >> 1), n-1 bits
    shr(rowbuf, tmp, 1); for (int k = 0; k < NW; k++) rowbuf[k] ^= tmp[k]; maskn(rowbuf, n - 1);
  }
  vcount = viol;
  return viol;
}
static int bottom_parity(void) {
  int b = 0; for (int j = 0; j < N; j++) if (((j & (N - 1)) == j) && p[j]) b ^= 1; return b;
}

// Phase 2 on bytes: values over the first C columns, rows < R
static unsigned char *v, *vr;
static int deep_eval(int C, int *bad) {
  memcpy(vr, v, C); int deep = -1; *bad = 0;
  for (int i = 0; i < R && i < C; i++) {
    int n = C - i, run = 0, big = 0;
    for (int j = 0; j < n; j++) {
      int x = vr[j];
      run = (x == 0 || x == 3) ? run + 1 : 0;
      if (run >= K && j < n - 2 * R) (*bad)++;  // ignore the ragged right edge
      if (x >= 2 && j < n - R) big = 1;
    }
    if (big) deep = i;
    for (int j = 0; j + 1 < n; j++) { int d = vr[j] - vr[j + 1]; vr[j] = d < 0 ? -d : d; }
  }
  return deep;
}

int main(int argc, char **argv) {
  N = atoi(argv[1]); L = atoi(argv[2]); K = atoi(argv[3]); rng ^= (uint64_t)atoll(argv[4]) * 0x9E3779B97F4A7C15ULL;
  W = atoi(argv[5]); R = atoi(argv[6]);
  for (int i = 0; i < 10; i++) xr();
  NW = (N + 63) / 64 + 1;
  rowbuf = calloc(NW, 8); tmp = calloc(NW, 8); acc = calloc(NW, 8); t2 = calloc(NW, 8);
  p = calloc(N, 1);
  for (int j = 0; j < N; j++) p[j] = xr() & 1;
  long viol = eval_parity(); int bp = bottom_parity();
  fprintf(stderr, "start viol=%ld bottom=%d\n", viol, bp);
  long it = 0;
  while (viol > 0 || bp) {
    int j;
    if (viol > 0) {
      int i = vi, c = vc, h = xr() % L; int k = (int)(xr() & (uint64_t)i);
      j = c + h + k; if (j >= N) continue;
    } else {
      do { j = xr() % N; } while ((j & (N - 1)) != j);
    }
    p[j] ^= 1;
    int svi = vi, svc = vc;
    long nv = eval_parity(); int nbp = bottom_parity();
    long o = viol * 2 + bp, no = nv * 2 + nbp;
    if (no <= o || xr() % 20 == 0) { viol = nv; bp = nbp; }
    else { p[j] ^= 1; vi = svi; vc = svc; }
    if (++it % 50 == 0) fprintf(stderr, "it=%ld viol=%ld bottom=%d\n", it, viol, bp);
    if (it > 200000) { fprintf(stderr, "giving up\n"); return 1; }
  }
  eval_parity();
  fprintf(stderr, "parity done after %ld moves; viol=%ld bottom=%d\n", it, vcount, bottom_parity());

  // Phase 2
  int C = W + 3 * R;
  v = calloc(C, 1); vr = calloc(C, 1);
  for (int j = 0; j < C; j++) v[j] = p[j];
  int bad, best = deep_eval(C, &bad), bestbad = bad;
  for (long t = 0; t < 400000; t++) {
    int j = xr() % W, old = v[j], nv;
    if (p[j]) nv = (old == 1) ? 3 : 1; else { int c[3] = {0, 2, 4}; nv = c[xr() % 3]; if (nv == old) continue; }
    v[j] = nv;
    int b2, d2 = deep_eval(C, &b2);
    if (b2 < bestbad || (b2 == bestbad && d2 >= best)) { best = d2; bestbad = b2; } else v[j] = old;
  }
  int has3 = 0, has4 = 0; for (int j = 0; j < W; j++) { has3 |= v[j] == 3; has4 |= v[j] == 4; }
  fprintf(stderr, "values: deepest row with an entry >= 2: %d; {0,3}-run violations: %d; has3=%d has4=%d\n",
          best, bestbad, has3, has4);
  // planes
  uint64_t *P[3]; for (int q = 0; q < 3; q++) P[q] = calloc(NW, 8);
  for (int j = 0; j < N; j++) {
    int x = j < C ? v[j] : p[j];
    if (x & 1) P[0][j / 64] |= 1ULL << (j % 64);
    if (x == 2 || x == 3) P[1][j / 64] |= 1ULL << (j % 64);
    if (x == 4) P[2][j / 64] |= 1ULL << (j % 64);
  }
  for (int q = 0; q < 3; q++) {
    int top = NW - 1; while (top > 0 && !P[q][top]) top--;
    printf("0x%llx", (unsigned long long)P[q][top]);
    for (int k = top - 1; k >= 0; k--) printf("%016llx", (unsigned long long)P[q][k]);
    printf("\n");
  }
  return 0;
}
