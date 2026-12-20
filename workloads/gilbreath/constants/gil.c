// Prototype: exact-geometry enumeration of Gilbreath sign cones by
// depth-first incremental double description. Cone integrals in long double
// (timing + validation); exact accumulation is a later step.
// Usage: gil depth [split_level task_index task_count]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#ifdef EXACT
#include <gmp.h>
static mpq_t leafN, leafV, tN[64], tV[64]; static int occ[64]; static mpz_t zP, zQ, zT, zD; static mpq_t qT;
static void tree_add(void){ int l=0; while(occ[l]){ mpq_add(leafN,leafN,tN[l]); mpq_add(leafV,leafV,tV[l]); occ[l]=0; l++; } mpq_set(tN[l],leafN); mpq_set(tV[l],leafV); occ[l]=1; }
#endif

#define MAXN 10
#define MAXR 512
#define MAXNODES 64
static int sg[MAXNODES], WEIGHT = 1, SYM = 0;
static long long wleaves = 0; /* sign patterns with a full-dimensional cone, mirror pairs counted twice */
typedef long long ll;
typedef __int128 i128;

static int N, DEPTH, NODES, M; // M = N + NODES constraints
typedef struct { ll v[MAXN]; uint64_t inc; } Ray;

static Ray stackR[MAXNODES + 2][MAXR];
static int stackN[MAXNODES + 2];
static ll form[MAXNODES + 2][MAXN]; // node forms (signed values) by node index
static int nodeL[MAXNODES], nodeRt[MAXNODES]; // parent indices (in node numbering, inputs are -1-i)
static long double accNum = 0, accVol = 0;
static ll leaves = 0, simplices = 0, maxRays = 0, maxSum = 0;
static ll constr[64][MAXN]; // constraint vectors by index (inputs first)

static ll gcdll(ll a, ll b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { ll t = a % b; a = b; b = t; } return a; }

static int rank_of(ll (*rows)[MAXN], int m) {
  // fraction-free elimination in i128 with gcd reduction
  i128 A[128][MAXN];
  for (int i = 0; i < m; i++) for (int j = 0; j < N; j++) A[i][j] = rows[i][j];
  int r = 0;
  for (int c = 0; c < N && r < m; c++) {
    int p = -1; for (int i = r; i < m; i++) if (A[i][c] != 0) { p = i; break; }
    if (p < 0) continue;
    if (p != r) for (int j = 0; j < N; j++) { i128 t = A[p][j]; A[p][j] = A[r][j]; A[r][j] = t; }
    for (int i = r + 1; i < m; i++) if (A[i][c] != 0) {
      i128 a = A[r][c], b = A[i][c]; ll g = 0;
      for (int j = 0; j < N; j++) { A[i][j] = a * A[i][j] - b * A[r][j]; }
      for (int j = 0; j < N; j++) { ll x = (ll)(A[i][j] < 0 ? -A[i][j] : A[i][j]); g = gcdll(g, x); }
      if (g > 1) for (int j = 0; j < N; j++) A[i][j] /= g;
    }
    r++;
  }
  return r;
}

static long double det_ld(ll (*V)[MAXN]) {
  long double A[MAXN][MAXN];
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) A[i][j] = V[i][j];
  long double d = 1;
  for (int k = 0; k < N; k++) {
    int p = k; for (int i = k + 1; i < N; i++) if (__builtin_fabsl(A[i][k]) > __builtin_fabsl(A[p][k])) p = i;
    if (A[p][k] == 0) return 0;
    if (p != k) { for (int j = 0; j < N; j++) { long double t = A[p][j]; A[p][j] = A[k][j]; A[k][j] = t; } d = -d; }
    d *= A[k][k];
    for (int i = k + 1; i < N; i++) { long double f = A[i][k] / A[k][k]; for (int j = k; j < N; j++) A[i][j] -= f * A[k][j]; }
  }
  return d;
}

// leaf: triangulate cone given by rays R[0..nr) with incidence, integrate apex form a
typedef unsigned __int128 u128;
// Ray sets as 512-bit masks (MAXR): depth 8 has leaf cones with more than 128 rays.
#define RW 8
#define MAXLR (64 * RW)
typedef struct { uint64_t w[RW]; } RS;
static inline RS rs_and(RS a, RS b){ RS r; for(int i=0;i<RW;i++) r.w[i]=a.w[i]&b.w[i]; return r; }
static inline int rs_eq(RS a, RS b){ for(int i=0;i<RW;i++) if(a.w[i]!=b.w[i]) return 0; return 1; }
static inline int rs_pc(RS a){ int c=0; for(int i=0;i<RW;i++) c+=__builtin_popcountll(a.w[i]); return c; }
static inline int rs_ctz(RS a){ for(int i=0;i<RW;i++) if(a.w[i]) return 64*i+__builtin_ctzll(a.w[i]); return MAXLR; }
static inline int rs_has(RS a, int i){ return (int)(a.w[i>>6]>>(i&63)&1); }
static inline void rs_set(RS *a, int i){ a->w[i>>6] |= 1ULL<<(i&63); }
static inline RS rs_first(int n){ RS r; for(int i=0;i<RW;i++){ int lo=64*i; r.w[i] = n>=lo+64 ? ~0ULL : n<=lo ? 0 : ((1ULL<<(n-lo))-1); } return r; }
static Ray *LR; static int LNR; static ll *LA; static RS TIGHT[64]; static int STOKES = 1;
static int simp[MAXN]; static int DD, DROP = -1;
static long double det_n(long double A[MAXN][MAXN], int n) {
  long double d = 1;
  for (int k = 0; k < n; k++) {
    int p = k; for (int i = k + 1; i < n; i++) if (__builtin_fabsl(A[i][k]) > __builtin_fabsl(A[p][k])) p = i;
    if (A[p][k] == 0) return 0;
    if (p != k) { for (int j = 0; j < n; j++) { long double t = A[p][j]; A[p][j] = A[k][j]; A[k][j] = t; } d = -d; }
    d *= A[k][k];
    for (int i = k + 1; i < n; i++) { long double f = A[i][k] / A[k][k]; for (int j = k; j < n; j++) A[i][j] -= f * A[k][j]; }
  }
  return d;
}
#ifdef EXACT
/* Bareiss elimination in GMP. Used when the int128 path would overflow. */
static long DET_FALLBACKS = 0;
static int det_mpz(ll M0[MAXN][MAXN], int n, mpz_t out) {
  static mpz_t B[MAXN][MAXN], prev, t; static int init = 0;
  if (!init) { for (int i=0;i<MAXN;i++) for (int j=0;j<MAXN;j++) mpz_init(B[i][j]); mpz_init(prev); mpz_init(t); init = 1; }
  for (int i=0;i<n;i++) for (int j=0;j<n;j++) mpz_set_si(B[i][j], M0[i][j]);
  mpz_set_ui(prev,1); int sign=1;
  for (int k=0;k<n-1;k++){
    int p=-1; for(int i=k;i<n;i++) if(mpz_sgn(B[i][k])){p=i;break;}
    if(p<0){ mpz_set_ui(out,0); return 0; }
    if(p!=k){ for(int j=0;j<n;j++) mpz_swap(B[p][j],B[k][j]); sign=-sign; }
    for(int i=k+1;i<n;i++) for(int j=k+1;j<n;j++){
      mpz_mul(t,B[i][j],B[k][k]); mpz_submul(t,B[i][k],B[k][j]); mpz_divexact(B[i][j],t,prev); }
    mpz_set(prev,B[k][k]);
  }
  mpz_abs(out,B[n-1][n-1]); (void)sign;
  return 1;
}
static int FORCE_MPZ = 0;
static int det_exact(ll M0[MAXN][MAXN], int n, mpz_t out) {
  if (FORCE_MPZ) return det_mpz(M0,n,out);
  i128 A[MAXN][MAXN]; for (int i=0;i<n;i++) for(int j=0;j<n;j++) A[i][j]=M0[i][j];
  i128 prev=1;
  for (int k=0;k<n-1;k++){
    int p=-1; for(int i=k;i<n;i++) if(A[i][k]!=0){p=i;break;}
    if(p<0){ mpz_set_ui(out,0); return 0; }
    if(p!=k){ for(int j=0;j<n;j++){i128 t=A[p][j];A[p][j]=A[k][j];A[k][j]=t;} }
    for(int i=k+1;i<n;i++) for(int j=k+1;j<n;j++){
      i128 a,b,c;
      if(__builtin_mul_overflow(A[i][j],A[k][k],&a)||__builtin_mul_overflow(A[i][k],A[k][j],&b)||__builtin_sub_overflow(a,b,&c)){
        DET_FALLBACKS++; return det_mpz(M0,n,out); }
      A[i][j]=c/prev; }
    prev=A[k][k];
  }
  i128 d=A[n-1][n-1]; if(d<0)d=-d;
  uint64_t hi=(uint64_t)(d>>64), lo=(uint64_t)d; mpz_set_ui(out,hi); mpz_mul_2exp(out,out,64); mpz_add_ui(out,out,lo);
  return 1;
}
#endif
static void emit(void) {
#ifdef EXACT
  { ll Mx[MAXN][MAXN]; ll sv[MAXN], lv[MAXN];
    for (int i=0;i<DD;i++){ ll ss=0,la=0; int cc=0; for(int j=0;j<N;j++){ ll x=LR[simp[i]].v[j]; ss+=x; la+=LA[j]*x; if(j!=DROP) Mx[i][cc++]=x; } sv[i]=ss; lv[i]=la; }
    det_exact(Mx, DD, zD);
    mpz_set_ui(zP,1); for(int i=0;i<DD;i++) mpz_mul_si(zP,zP,sv[i]);
    mpz_set_ui(zQ,0); for(int i=0;i<DD;i++){ mpz_divexact_ui(zT,zP,sv[i]); mpz_addmul_ui(zQ,zT,0); if(lv[i]>=0) mpz_addmul_ui(zQ,zT,lv[i]); else mpz_submul_ui(zQ,zT,-lv[i]); }
    ll w = (DROP>=0)? N : 1;
    // volume term D/(w P)
    mpz_set(mpq_numref(qT),zD); mpz_mul_si(mpq_denref(qT),zP,w); mpq_canonicalize(qT); mpq_add(leafV,leafV,qT);
    // moment term D Q /(w P^2)
    mpz_mul(mpq_numref(qT),zD,zQ); mpz_mul(mpq_denref(qT),zP,zP); mpz_mul_si(mpq_denref(qT),mpq_denref(qT),w); mpq_canonicalize(qT); mpq_add(leafN,leafN,qT);
  }
#endif
  long double A[MAXN][MAXN], P = 1, sumL = 0;
  for (int i = 0; i < DD; i++) {
    ll ss = 0, la = 0; int cc = 0;
    for (int j = 0; j < N; j++) { ll x = LR[simp[i]].v[j]; ss += x; la += LA[j] * x; if (j != DROP) A[i][cc++] = x; }
    if (ss > maxSum) maxSum = ss;
    P *= ss; sumL += (long double)la / ss;
  }
  long double D = __builtin_fabsl(det_n(A, DD));
  long double w = (DROP >= 0) ? 1.0L / N : 1.0L;
  accVol += w * D / P; accNum += w * D / P * sumL; simplices++;
}
static void tri(RS S, int d, int depth) {
  int cnt = rs_pc(S);
  if (cnt == d) { int k = depth; for (int i = 0; i < LNR; i++) if (rs_has(S, i)) simp[k++] = i; emit(); return; }
  int r0 = rs_ctz(S);
  RS Ts[64]; int nt = 0;
  for (int c = 0; c < M; c++) {
    RS T = rs_and(S, TIGHT[c]);
    if (rs_eq(T, S) || rs_pc(T) < d - 1) continue;
    int dup = 0; for (int k = 0; k < nt; k++) if (rs_eq(Ts[k], T)) { dup = 1; break; }
    if (!dup) Ts[nt++] = T;
  }
  for (int a = 0; a < nt; a++) {
    RS T = Ts[a];
    if (rs_has(T, r0)) continue;
    int facet = 1;
    for (int b = 0; b < nt; b++) if (b != a && rs_eq(rs_and(Ts[b], T), T)) { facet = 0; break; }
    if (!facet) continue;
    simp[depth] = r0;
    tri(T, d - 1, depth + 1);
  }
}
static void leaf0(Ray *R, int nr, ll *a);
static void leaf(Ray *R, int nr, ll *a) {
  long double v0 = accVol, n0 = accNum;
  leaf0(R,nr,a);
  if (WEIGHT == 2) { accVol += accVol - v0; accNum += accNum - n0; }
#ifdef EXACT
  if (WEIGHT == 2) { mpq_add(leafN,leafN,leafN); mpq_add(leafV,leafV,leafV); }
  tree_add();
#endif
}
static void leaf0(Ray *R, int nr, ll *a) {
  if (nr > MAXLR) { fprintf(stderr, "too many rays %d\n", nr); exit(1); }
  LR = R; LNR = nr; LA = a; leaves++; wleaves += WEIGHT;
#ifdef EXACT
  mpq_set_ui(leafN,0,1); mpq_set_ui(leafV,0,1);
#endif
  for (int c = 0; c < M; c++) { TIGHT[c] = rs_first(0); for (int i = 0; i < nr; i++) if (R[i].inc >> c & 1) rs_set(&TIGHT[c], i); }
  if (nr > maxRays) maxRays = nr;
  RS S = rs_first(nr);
  if (!STOKES) { DD = N; DROP = -1; tri(S, N, 0); return; }
  RS Ts[64]; int cs[64], nt = 0;
  for (int c = 0; c < M; c++) {
    RS T = TIGHT[c];
    if (rs_eq(T, S) || rs_pc(T) < N - 1) continue;
    int dup = 0; for (int k = 0; k < nt; k++) if (rs_eq(Ts[k], T)) { dup = 1; if (c < N) cs[k] = c; break; }
    if (!dup) { cs[nt] = c; Ts[nt++] = T; }
  }
  for (int a = 0; a < nt; a++) {
    if (cs[a] >= N) continue;
    int facet = 1;
    for (int b = 0; b < nt; b++) if (b != a && rs_eq(rs_and(Ts[b], Ts[a]), Ts[a])) { facet = 0; break; }
    if (!facet) continue;
    DD = N - 1; DROP = cs[a];
    tri(Ts[a], N - 1, 0);
  }
}
static int splitLevel = -1, task = 0, ntask = 1; static ll taskCounter = 0;

static int prefixLen = 0; static unsigned prefixBits = 0;

static void dfs(int k) { // k = index of node to add (0..NODES-1)
  Ray *R = stackR[k]; int nr = stackN[k];
  if (k == NODES) { leaf(R, nr, form[NODES - 1]); return; }
  if (SYM && k == N - 1) { int n = N - 1, cmp = 0;
    for (int i = 0; i < n && !cmp; i++) { int a = sg[i], b = -sg[n - 1 - i]; if (a != b) cmp = (a > b) ? -1 : 1; }
    if (cmp < 0) return; WEIGHT = cmp > 0 ? 2 : 1; }
  if (k == splitLevel) { if ((taskCounter++ % ntask) != task) return; }
  int ci = N + k; // constraint index
  ll h[MAXN];
  ll *fl = nodeL[k] < 0 ? NULL : form[nodeL[k]], *fr = form[nodeRt[k]];
  for (int j = 0; j < N; j++) {
    ll l = nodeL[k] < 0 ? (j == -1 - nodeL[k]) : fl[j];
    ll r = nodeRt[k] < 0 ? (j == -1 - nodeRt[k]) : 0;
    if (nodeRt[k] >= 0) r = fr[j]; else r = (j == -1 - nodeRt[k]);
    if (nodeL[k] < 0) l = (j == -1 - nodeL[k]);
    h[j] = l - r;
  }
  (void)fr;
  ll val[MAXR]; int pos[MAXR], neg[MAXR], zer[MAXR], np = 0, nn = 0, nz = 0;
  for (int i = 0; i < nr; i++) {
    ll s = 0; for (int j = 0; j < N; j++) s += h[j] * R[i].v[j];
    val[i] = s;
    if (s > 0) pos[np++] = i; else if (s < 0) neg[nn++] = i; else zer[nz++] = i;
  }
  // new rays from adjacent pos/neg pairs
  static Ray newR[MAXNODES][MAXR]; int nw = 0; Ray *W = newR[k];
  for (int a = 0; a < np; a++) for (int b = 0; b < nn; b++) {
    int p = pos[a], q = neg[b];
    uint64_t Z = R[p].inc & R[q].inc;
    if (__builtin_popcountll(Z) < N - 2) continue;
    int adj = 1;
    for (int i = 0; i < nr; i++) if (i != p && i != q && (R[i].inc & Z) == Z) { adj = 0; break; }
    if (!adj) continue;
    if (nw == MAXR) { fprintf(stderr, "MAXR\n"); exit(1); }
    ll vp = val[p], vq = -val[q]; ll g = 0;
    for (int j = 0; j < N; j++) {
      ll x, y;
      if (__builtin_mul_overflow(vp, R[q].v[j], &x) || __builtin_mul_overflow(vq, R[p].v[j], &y) || __builtin_add_overflow(x, y, &W[nw].v[j])) { fprintf(stderr, "ray overflow\n"); exit(3); }
      g = gcdll(g, W[nw].v[j]); }
    for (int j = 0; j < N; j++) W[nw].v[j] /= g;
    W[nw].inc = Z | (1ULL << ci);
    nw++;
  }
  for (int sgn = 1; sgn >= -1; sgn -= 2) {
    if (k < prefixLen && ((prefixBits >> k & 1) ? -1 : 1) != sgn) continue;
    int *side = sgn > 0 ? pos : neg; int ns = sgn > 0 ? np : nn;
    if (ns == 0) continue; // child lower-dimensional
    if (ns + nz + nw > MAXR) { fprintf(stderr, "MAXR\n"); exit(1); }
    Ray *C = stackR[k + 1]; int m = 0;
    for (int i = 0; i < ns; i++) C[m++] = R[side[i]];
    for (int i = 0; i < nz; i++) { C[m] = R[zer[i]]; C[m].inc |= 1ULL << ci; m++; }
    for (int i = 0; i < nw; i++) C[m++] = W[i];
    stackN[k + 1] = m;
    for (int j = 0; j < N; j++) form[k][j] = sgn * h[j];
    sg[k] = sgn;
    dfs(k + 1);
  }
}

int main(int argc, char **argv) {
  DEPTH = atoi(argv[1]); N = DEPTH + 1; NODES = DEPTH * (DEPTH + 1) / 2; M = N + NODES;
  if (getenv("SYM")) SYM = 1;
#ifdef EXACT
  if (getenv("FORCE_MPZ")) FORCE_MPZ = 1;
#endif
  if (argc > 2 && argv[2][0] == 'r') { prefixLen = atoi(argv[3]); srand(atoi(argv[4])); prefixBits = 0; for (int i = 0; i < prefixLen; i++) prefixBits |= (unsigned)(rand() & 1) << i; }
  else if (argc > 2) { splitLevel = atoi(argv[2]); task = atoi(argv[3]); ntask = atoi(argv[4]); }
  if (M > 64) { fprintf(stderr, "M>64\n"); return 1; }
  // node numbering level by level; level 0 = inputs (encoded -1-i)
  int prev[MAXN], cur[MAXN], idx = 0;
  for (int i = 0; i < N; i++) prev[i] = -1 - i;
  for (int lev = 1; lev <= DEPTH; lev++) {
    for (int j = 0; j + 1 < N - lev + 1; j++) { nodeL[idx] = prev[j]; nodeRt[idx] = prev[j + 1]; cur[j] = idx++; }
    memcpy(prev, cur, sizeof(prev));
  }
  // initial cone: orthant
  for (int i = 0; i < N; i++) {
    memset(stackR[0][i].v, 0, sizeof(ll) * MAXN); stackR[0][i].v[i] = 1;
    stackR[0][i].inc = ((1ULL << N) - 1) & ~(1ULL << i);
  }
  stackN[0] = N;
#ifdef EXACT
  mpq_init(leafN); mpq_init(leafV); mpq_init(qT); mpz_init(zP); mpz_init(zQ); mpz_init(zT); mpz_init(zD);
  for(int i=0;i<64;i++){ mpq_init(tN[i]); mpq_init(tV[i]); }
#endif
  clock_t t0 = clock();
  if (DEPTH == 0) { printf("c_0 = 1\n"); return 0; }
  dfs(0);
  double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
  printf("weighted_leaves %lld\n", wleaves);
  printf("depth %d leaves %lld simplices %lld maxRays %lld maxRaySum %lld vol %.18Lf c %.15Lf time %.2fs (%.2f us/leaf)\n",
         DEPTH, leaves, simplices, maxRays, maxSum, accVol, accNum, dt, dt / leaves * 1e6);
#ifdef EXACT
  mpq_set_ui(leafN,0,1); mpq_set_ui(leafV,0,1);
  for(int i=0;i<64;i++) if(occ[i]){ mpq_add(leafN,leafN,tN[i]); mpq_add(leafV,leafV,tV[i]); }
  double dt2 = (double)(clock() - t0) / CLOCKS_PER_SEC;
  printf("exact time %.2fs  vol = ", dt2); mpq_out_str(stdout,10,leafV); printf("\nDET_FALLBACKS %ld\nNUM_DIGITS %zu DEN_DIGITS %zu\nc = ", DET_FALLBACKS, mpz_sizeinbase(mpq_numref(leafN),10), mpz_sizeinbase(mpq_denref(leafN),10)); mpq_out_str(stdout,10,leafN); printf("\n");
#endif
  return 0;
}
