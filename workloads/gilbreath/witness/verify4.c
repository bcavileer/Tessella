// Brute-force check of a witness for deterministic_criterion_uniform (any M).
// Reads three hex planes (P0 parity, P1 "2 bit", P2 "value 4") as written by search4.c and
// checks on the full triangle of the first N entries, all rows:
//   (i)   every entry of row 0 is at most 2^M;
//   (ii)  no window of L entries in any row is all zero;
//   (iii) for 2 <= d <= 2^M, no window of K entries in any row is valued in {0, d};
// and reports the bottom entry, the deepest row holding an entry >= 2 and the entry counts.
// Usage: ./verify4 N L K M < planes.txt
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int hexbit(const char *h, int j) { // bit j of a 0x... string
  int len = strlen(h); int pos = len - 1 - j / 4;
  if (pos < 2) return 0;
  char c = h[pos]; int x = (c <= '9') ? c - '0' : (c | 32) - 'a' + 10;
  return (x >> (j % 4)) & 1;
}

int main(int argc, char **argv) {
  int N = atoi(argv[1]), L = atoi(argv[2]), K = atoi(argv[3]), M = atoi(argv[4]);
  int D = 1 << M;
  static char line[3][1 << 16];
  for (int q = 0; q < 3; q++) { if (!fgets(line[q], sizeof line[q], stdin)) return 2; line[q][strcspn(line[q], "\n")] = 0; }
  unsigned char *r = malloc(N);
  long cnt[8] = {0};
  for (int j = 0; j < N; j++) {
    int b0 = hexbit(line[0], j), b1 = hexbit(line[1], j), b2 = hexbit(line[2], j);
    r[j] = b0 ? 1 + 2 * b1 : (b2 ? 4 : 2 * b1);
    cnt[r[j]]++;
  }
  int bad = 0;
  for (int j = 0; j < N; j++) if (r[j] > D) { bad++; }
  printf("row 0 counts: 0:%ld 1:%ld 2:%ld 3:%ld 4:%ld; (i) violations %d\n", cnt[0], cnt[1], cnt[2], cnt[3], cnt[4], bad);
  long vii = 0, viii = 0; int deep = -1, maxz = 0, maxb = 0;
  for (int i = 0; i < N; i++) {
    int n = N - i, z = 0; int big = 0;
    int run[17] = {0};
    for (int j = 0; j < n; j++) {
      int x = r[j];
      z = x ? 0 : z + 1; if (z > maxz) maxz = z; if (z >= L) vii++;
      for (int d = 2; d <= D; d++) {
        run[d] = (x == 0 || x == d) ? run[d] + 1 : 0;
        if (run[d] > maxb) maxb = run[d];
        if (run[d] >= K) viii++;
      }
      if (x >= 2) big = 1;
    }
    if (big) deep = i;
    for (int j = 0; j + 1 < n; j++) { int d = r[j] - r[j + 1]; r[j] = d < 0 ? -d : d; }
  }
  printf("(ii) violations %ld (longest zero run %d); (iii) violations %ld (longest {0,d} run %d)\n",
         vii, maxz, viii, maxb);
  printf("deepest row with an entry >= 2: %d; bottom entry: %d\n", deep, r[0]);
  return (bad || vii || viii) ? 1 : 0;
}
