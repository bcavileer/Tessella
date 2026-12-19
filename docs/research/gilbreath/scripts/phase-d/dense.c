// Phase D: Gilbreath's left diagonal for dense random models.
//
// Top row a_1, a_2, ... independent. Adding a_n updates the right diagonal of the
// triangle: D'_0 = a_n, D'_{k+1} = |D_k - D'_k|. The new last entry D'_{n-1} is the
// left-diagonal entry b_n (the bottom vertex of the triangle on a_1..a_n). The
// Gilbreath property for the model is b_n <= 1 for all large n.
//
// Models (parameter c or alpha):
//   unif  a_n uniform on {0, ..., floor(c n)}
//   geom  a_n geometric on {0, 1, ...} with mean c n
//   pow   a_n uniform on {0, ..., floor(n^alpha)}
//   gapc  a_n = 1 + geometric with mean (log n)/2 (a Cramér-type model of half-gaps)
//
// Output: for each dyadic bin [2^k, 2^(k+1)): the share of n with b_n >= 2 and with
// b_n >= 4, the mean of b_n, the share of n where a_n exceeds the sum of the old right
// diagonal (PR 154's dominance event) and the share where that coincides with failure,
// failure episodes per seed (runs of consecutive failures), and how many seeds fail.
//
// Build: gcc -O3 -march=native -fopenmp dense.c -o dense -lm
// Run:   ./dense model param N seeds [seed0]
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>

static inline uint64_t splitmix(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static inline double unit(uint64_t *s) { return (splitmix(s) >> 11) * (1.0 / 9007199254740992.0); }
static inline uint64_t uniform_upto(uint64_t *s, uint64_t m) { // uniform on {0..m}
  return m == UINT64_MAX ? splitmix(s) : (uint64_t)(((unsigned __int128)splitmix(s) * (m + 1)) >> 64);
}
static inline uint64_t geometric_mean(uint64_t *s, double mu) { // P(k) = (1-q) q^k, mean mu
  if (mu <= 0) return 0;
  double q = mu / (1.0 + mu);
  double u = unit(s); if (u <= 0) u = 1e-300;
  return (uint64_t)floor(log(u) / log(q));
}

int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: dense model param N seeds [seed0]\n"); return 1; }
  const char *model = argv[1]; double par = atof(argv[2]);
  int64_t N = atoll(argv[3]); int seeds = atoi(argv[4]); uint64_t seed0 = argc > 5 ? strtoull(argv[5], 0, 10) : 1;
  int K = 0; while ((1LL << K) <= N) K++;
  int64_t *fail = calloc(K * seeds, sizeof(int64_t)), *big = calloc(K * seeds, sizeof(int64_t));
  int64_t *dom = calloc(K * seeds, sizeof(int64_t)), *domfail = calloc(K * seeds, sizeof(int64_t));
  int64_t *epi = calloc(K * seeds, sizeof(int64_t));  /* failure episodes: b_n >= 2 and b_{n-1} <= 1 */
  double *sum = calloc(K * seeds, sizeof(double));
  int64_t *lastFail = calloc(seeds, sizeof(int64_t));
  #pragma omp parallel for schedule(dynamic, 1)
  for (int sd = 0; sd < seeds; sd++) {
    uint64_t h = seed0 ^ 0x5851f42d4c957f2dULL; splitmix(&h); h ^= (uint64_t)sd * 0xd1342543de82ef95ULL;
    uint64_t st = splitmix(&h); st ^= splitmix(&h) << 1;  /* hashed so seed streams do not overlap */
    uint64_t *D = malloc(sizeof(uint64_t) * (N + 1)); int prevFail = 0;
    for (int64_t n = 1; n <= N; n++) {
      uint64_t a;
      if (!strcmp(model, "unif")) a = uniform_upto(&st, (uint64_t)floor(par * n));
      else if (!strcmp(model, "geom")) a = geometric_mean(&st, par * n);
      else if (!strcmp(model, "pow")) a = uniform_upto(&st, (uint64_t)floor(pow((double)n, par)));
      else a = 1 + geometric_mean(&st, log((double)n + 1) / 2);
      // dominance: a exceeds the sum of the old right diagonal (PR 154's mechanism)
      unsigned __int128 S = 0; for (int64_t k = 0; k + 1 < n; k++) S += D[k];
      int isdom = n > 1 && (unsigned __int128)a > S;
      // update the right diagonal: D[0..n-2] old, write D'[0..n-1]
      uint64_t prevOld = D[0], cur = a;
      int64_t m = n - 1;
      if (m == 0) { D[0] = a; }
      else {
        D[0] = a;
        for (int64_t k = 0; k < m; k++) {
          uint64_t old = (k + 1 < m) ? D[k + 1] : 0;
          uint64_t nxt = prevOld > cur ? prevOld - cur : cur - prevOld;
          D[k + 1] = nxt; cur = nxt; prevOld = old;
        }
      }
      uint64_t b = D[n - 1];
      int bin = 63 - __builtin_clzll((uint64_t)n);
      sum[sd * K + bin] += (double)b;
      if (b >= 2) { fail[sd * K + bin]++; lastFail[sd] = n; if (!prevFail) epi[sd * K + bin]++; }
      prevFail = b >= 2;
      if (isdom) { dom[sd * K + bin]++; if (b >= 2) domfail[sd * K + bin]++; }
      if (b >= 4) big[sd * K + bin]++;
    }
    free(D);
  }
  printf("# model=%s param=%g N=%lld seeds=%d\n# bin_lo bin_hi fail_share big_share mean_b dom_share fail_and_dom_share episodes_per_seed seeds_failing\n", model, par, (long long)N, seeds);
  for (int k = 0; k < K; k++) {
    int64_t lo = 1LL << k, hi = (1LL << (k + 1)) - 1; if (hi > N) hi = N;
    int64_t f = 0, g = 0, dm = 0, df = 0, ep = 0, sf = 0; double sm = 0;
    for (int sd = 0; sd < seeds; sd++) { f += fail[sd * K + k]; g += big[sd * K + k]; sm += sum[sd * K + k]; dm += dom[sd * K + k]; df += domfail[sd * K + k]; ep += epi[sd * K + k]; sf += fail[sd * K + k] > 0; }
    double cnt = (double)(hi - lo + 1) * seeds;
    printf("BIN %lld %lld %.6g %.6g %.6g %.6g %.6g %.6g %lld\n", (long long)lo, (long long)hi, f / cnt, g / cnt, sm / cnt, dm / cnt, df / cnt, (double)ep / seeds, (long long)sf);
  }
  int64_t mx = 0; double mean = 0; for (int sd = 0; sd < seeds; sd++) { if (lastFail[sd] > mx) mx = lastFail[sd]; mean += lastFail[sd]; }
  printf("LASTFAIL max %lld mean %.1f\n", (long long)mx, mean / seeds);
  return 0;
}
