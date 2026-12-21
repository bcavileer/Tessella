// Phase D mechanism probe: what sets off failure bursts in dense random models.
//
// Same update as dense.c: appending a_n updates the right diagonal, and the new last entry is the
// left-diagonal entry b_n; a failure at n is b_n >= 2. An episode is a maximal run of failures.
//
// Models (c scales the mean; E and T are the optional extra arguments):
//   geom c          geometric on {0, 1, ...}, mean c n
//   geomcap c T     geom, values above T c n redrawn (upper tail removed)
//   unif c          uniform on {0, ..., floor(c n)}
//   unifmix c E T   unif; with probability E instead uniform on {0, ..., floor(T c n)}
//   expcont c       floor of a continuous exponential with mean c n
//   inject c E T    unif background, a_T = floor(E T)
//   injectg c E T   geom background capped at 2 c n, a_T = floor(E T)
//   injectu c E T   uncapped geom background, a_T = floor(E T)
//   injectr c E T   uncapped geom background, a_T = max{a_k : T/2 <= k < T} + floor(E c T)
//
// Output, summed over seeds:
//   BIN       per dyadic bin [2^k, 2^(k+1)): failing n, episodes, seeds with a failure, the share
//             of steps whose deep half (depths n/2 .. n-2 of the new diagonal) holds an entry >= 2
//             ("contaminated"), and contamination onsets
//   DEEPMAX   for n >= 1024: steps without and with a failure, by the deep-half maximum (19 = >= 19)
//   ONSETGAP  a_n / (c n) at episode onsets, n >= 256, bins of 1/4
//   ONSETREC  (n - r) / r at episode onsets, n >= 256, r the last local record (a_r above every a_k
//             with r/2 <= k < r), bins of 1/512; NULLREC is the same at every 97th n, as a baseline
//   ECHO      for n >= 1024: failures, and how many lie at a return of an earlier dominance event
//             s (a_s above the sum of the old right diagonal, excess e_s) with the binary digits of
//             s - 1 among those of n - 1 and 2 e_s >= n - s; then how many lie at a return (by
//             Lucas, in the triangle below row r) of the latest maximum so far of one of rows
//             r = 0..47, and of those how many with b_n at least a quarter of that maximum;
//             NULLECHO is the same at every 97th n
//   ROUTEDMAX for n >= 1024: max of a_s / n over s <= n with the binary digits of s - 1 among those
//             of n - 1, at failures and (NULLROUTED) at every 97th n, bins of 0.05 (last = >= 1.95)
//   AFTER     inject models only: failures after T and seeds failing after T
//   LASTFAIL  largest failing n over all seeds
//
// Usage: ./probe model c N seeds seed0 [E] [T]
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define NH 40
#define NR 64

static inline uint64_t splitmix(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static inline double unit(uint64_t *s) { return ((splitmix(s) >> 11) + 0.5) * (1.0 / 9007199254740992.0); }
static inline uint64_t uni(uint64_t *s, uint64_t m) { return (uint64_t)(((unsigned __int128)splitmix(s) * (m + 1)) >> 64); }
static inline uint64_t geo(uint64_t *s, double mu) { double q = mu / (1 + mu); return (uint64_t)floor(log(unit(s)) / log(q)); }
static inline int binOf(int64_t n) { return 63 - __builtin_clzll((uint64_t)n); }

int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: %s model c N seeds seed0 [E] [T]\n", argv[0]); return 2; }
  const char *model = argv[1]; double c = atof(argv[2]); int64_t N = atoll(argv[3]);
  int seeds = atoi(argv[4]); uint64_t seed0 = strtoull(argv[5], 0, 10);
  double E = argc > 6 ? atof(argv[6]) : 0, T = argc > 7 ? atof(argv[7]) : 0;
  if (!strcmp(model, "geomcap")) T = E;
  int inject = !strncmp(model, "inject", 6);
  int K = 0; while ((1LL << K) <= N) K++;
  int64_t *fail = calloc((size_t)K * seeds, 8), *epi = calloc((size_t)K * seeds, 8);
  int64_t *ctime = calloc((size_t)K * seeds, 8), *cons = calloc((size_t)K * seeds, 8);
  int64_t *hgap = calloc((size_t)NH * seeds, 8), *hrec = calloc((size_t)NR * seeds, 8);
  int64_t *hnull = calloc((size_t)NR * seeds, 8), *tab = calloc((size_t)40 * seeds, 8);
  int64_t *last = calloc(seeds, 8), *after = calloc(seeds, 8), *echo = calloc((size_t)8 * seeds, 8);
  int64_t *hroute = calloc((size_t)80 * seeds, 8);
  #pragma omp parallel for schedule(dynamic, 1)
  for (int sd = 0; sd < seeds; sd++) {
    uint64_t h = seed0 ^ 0x5851f42d4c957f2dULL; splitmix(&h); h ^= (uint64_t)sd * 0xd1342543de82ef95ULL;
    uint64_t st = splitmix(&h); st ^= splitmix(&h) << 1;
    uint64_t *D = calloc(N + 1, 8), *A = calloc(N + 1, 8);
    int64_t *dq = calloc(N + 1, 8), qh = 0, qt = 0, lastRec = 0;
    int64_t *ds = calloc(N + 1, 8), *dx = calloc(N + 1, 8), nd = 0;
    enum { NROW = 48 }; uint64_t *rows[NROW], rmax[NROW]; int64_t rarg[NROW];
    for (int r = 0; r < NROW; r++) { rows[r] = calloc(N + 1, 8); rmax[r] = 0; rarg[r] = -1; }
    int prev = 0, pc = 0;
    for (int64_t n = 1; n <= N; n++) {
      double mu = c * n; uint64_t a;
      if (inject && n == (int64_t)T) {
        if (!strcmp(model, "injectr")) {
          uint64_t w = 0; for (int64_t k = (n + 1) / 2; k < n; k++) if (A[k] > w) w = A[k];
          a = w + (uint64_t)floor(E * mu);
        } else a = (uint64_t)floor(E * n);
      }
      else if (!strcmp(model, "geom") || !strcmp(model, "injectu") || !strcmp(model, "injectr")) a = geo(&st, mu);
      else if (!strcmp(model, "geomcap")) { do a = geo(&st, mu); while (a > T * mu); }
      else if (!strcmp(model, "injectg")) { do a = geo(&st, mu); while (a > 2 * mu); }
      else if (!strcmp(model, "unif") || !strcmp(model, "inject")) a = uni(&st, (uint64_t)floor(mu));
      else if (!strcmp(model, "unifmix")) a = (unit(&st) < E) ? uni(&st, (uint64_t)floor(T * mu)) : uni(&st, (uint64_t)floor(mu));
      else if (!strcmp(model, "expcont")) a = (uint64_t)floor(-mu * log(unit(&st)));
      else { fprintf(stderr, "unknown model %s\n", model); exit(2); }
      // local records of the gaps over the window [n/2, n)
      A[n] = a; while (qt > qh && dq[qh] < (n + 1) / 2) qh++;
      if (n >= 4 && (qt == qh || a > A[dq[qh]])) lastRec = n;
      while (qt > qh && A[dq[qt - 1]] <= a) qt--;
      dq[qt++] = n;
      // dominance events: a_n above the sum of the old right diagonal
      { uint64_t sum = 0; for (int64_t k = 0; k < n - 1; k++) sum += D[k];
        if (a > sum) { ds[nd] = n; dx[nd] = (int64_t)(a - sum); nd++; } }
      // update the right diagonal
      uint64_t prevOld = D[0], cur = a; int64_t m = n - 1; D[0] = a;
      for (int64_t k = 0; k < m; k++) {
        uint64_t old = (k + 1 < m) ? D[k + 1] : 0;
        uint64_t nxt = prevOld > cur ? prevOld - cur : cur - prevOld;
        D[k + 1] = nxt; cur = nxt; prevOld = old;
      }
      uint64_t b = D[n - 1];
      int bn = binOf(n), f = b >= 2;
      if (n >= 64) {
        uint64_t dm = 0; for (int64_t k = n / 2; k < n - 1; k++) if (D[k] > dm) dm = D[k];
        int cont = dm >= 2;
        if (cont) { ctime[sd * K + bn]++; if (!pc) cons[sd * K + bn]++; }
        pc = cont;
        if (n >= 1024) { int q = dm >= 19 ? 19 : (int)dm; tab[sd * 40 + q * 2 + f]++; }
      }
      // rows 0..NROW-1 of the triangle gain their column n-1-r; track each row's latest maximum
      for (int r = 0; r < NROW && r < n; r++) {
        int64_t col = n - 1 - r;
        uint64_t v = r == 0 ? a : (rows[r - 1][col] > rows[r - 1][col + 1] ? rows[r - 1][col] - rows[r - 1][col + 1]
                                                                        : rows[r - 1][col + 1] - rows[r - 1][col]);
        rows[r][col] = v; if (v >= rmax[r]) { rmax[r] = v; rarg[r] = col; }
      }
      if (n >= 1024 && (f || n % 97 == 0)) {
        int hit = 0, rhit = 0, rbig = 0;
        for (int64_t t = 0; t < nd && !hit; t++)
          if (((n - 1) & (ds[t] - 1)) == ds[t] - 1 && 2 * dx[t] >= n - ds[t]) hit = 1;
        for (int r = 0; r < NROW && r < n; r++) {
          int64_t sc = rarg[r], depth = n - 1 - r;
          if (sc >= 0 && sc <= depth && (sc & depth) == sc) { rhit = 1; if (f && 4 * b >= rmax[r]) rbig = 1; }
        }
        int o = f ? 0 : 4;
        echo[sd * 8 + o]++; echo[sd * 8 + o + 1] += hit; echo[sd * 8 + o + 2] += rhit; echo[sd * 8 + o + 3] += rbig;
        double rr = 0;
        for (int64_t t = 1; t <= n; t++)
          if (((n - 1) & (t - 1)) == t - 1 && (double)A[t] / n > rr) rr = (double)A[t] / n;
        int hb = (int)(rr * 20); if (hb > 39) hb = 39;
        hroute[sd * 80 + (f ? 0 : 40) + hb]++;
      }
      if (n >= 256 && n % 97 == 0 && lastRec) {
        int hb = (int)((double)(n - lastRec) / lastRec * 512); if (hb >= NR) hb = NR - 1; hnull[sd * NR + hb]++;
      }
      if (f) {
        fail[sd * K + bn]++; last[sd] = n;
        if (inject && n > (int64_t)T) after[sd]++;
        if (!prev) {
          epi[sd * K + bn]++;
          if (n >= 256) {
            int hb = (int)(a / mu * 4); if (hb >= NH) hb = NH - 1; hgap[sd * NH + hb]++;
            if (lastRec) { hb = (int)((double)(n - lastRec) / lastRec * 512); if (hb >= NR) hb = NR - 1; hrec[sd * NR + hb]++; }
          }
        }
      }
      prev = f;
    }
    free(D); free(A); free(dq); free(ds); free(dx);
    for (int r = 0; r < NROW; r++) free(rows[r]);
  }
  printf("# model=%s c=%g N=%lld seeds=%d seed0=%llu E=%g T=%g\n", model, c, (long long)N, seeds, (unsigned long long)seed0, E, T);
  for (int k = 6; k < K; k++) {
    int64_t f = 0, ep = 0, sf = 0, ct = 0, co = 0;
    for (int sd = 0; sd < seeds; sd++) {
      f += fail[sd * K + k]; ep += epi[sd * K + k]; sf += fail[sd * K + k] > 0;
      ct += ctime[sd * K + k]; co += cons[sd * K + k];
    }
    int64_t width = ((1LL << (k + 1)) - 1 < N ? (1LL << (k + 1)) - 1 : N) - (1LL << k) + 1;
    printf("BIN %lld fails %lld episodes %lld seeds_failing %lld contfrac %.3f contonsets %lld\n",
           1LL << k, (long long)f, (long long)ep, (long long)sf, (double)ct / ((double)seeds * width), (long long)co);
  }
  printf("DEEPMAX q ok fail\n");
  for (int q = 0; q < 20; q++) {
    int64_t o = 0, f = 0; for (int sd = 0; sd < seeds; sd++) { o += tab[sd * 40 + q * 2]; f += tab[sd * 40 + q * 2 + 1]; }
    if (o + f) printf("DEEPMAX %d %lld %lld\n", q, (long long)o, (long long)f);
  }
  const char *names[3] = {"ONSETGAP", "ONSETREC", "NULLREC"};
  int64_t *hs[3] = {hgap, hrec, hnull}; int nb[3] = {NH, NR, NR};
  for (int j = 0; j < 3; j++) {
    printf("%s", names[j]);
    for (int b = 0; b < nb[j]; b++) { int64_t t = 0; for (int sd = 0; sd < seeds; sd++) t += hs[j][sd * nb[j] + b]; printf(" %lld", (long long)t); }
    printf("\n");
  }
  { int64_t e[8] = {0}; for (int sd = 0; sd < seeds; sd++) for (int k = 0; k < 8; k++) e[k] += echo[sd * 8 + k];
    printf("ECHO failures %lld at_return %lld at_rowmax_return %lld with_b_ge_max/4 %lld\n",
           (long long)e[0], (long long)e[1], (long long)e[2], (long long)e[3]);
    printf("NULLECHO indices %lld at_return %lld at_rowmax_return %lld\n", (long long)e[4], (long long)e[5], (long long)e[6]); }
  for (int o = 0; o < 2; o++) {
    printf(o ? "NULLROUTED" : "ROUTEDMAX");
    for (int b = 0; b < 40; b++) { int64_t t = 0; for (int sd = 0; sd < seeds; sd++) t += hroute[sd * 80 + o * 40 + b]; printf(" %lld", (long long)t); }
    printf("\n");
  }
  if (inject) {
    int64_t af = 0, sa = 0; for (int sd = 0; sd < seeds; sd++) { af += after[sd]; sa += after[sd] > 0; }
    printf("AFTER fails %lld seeds_failing %lld\n", (long long)af, (long long)sa);
  }
  int64_t mx = 0; for (int sd = 0; sd < seeds; sd++) if (last[sd] > mx) mx = last[sd];
  printf("LASTFAIL %lld\n", (long long)mx);
  return 0;
}
