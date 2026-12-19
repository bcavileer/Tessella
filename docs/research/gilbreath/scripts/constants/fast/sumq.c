/* Add up the exact "vol = p/q" and "c = p/q" lines of gil shard outputs.
   gcc -O2 -o sumq sumq.c -lgmp ; ./sumq shard-*.out
   Fails if any file lacks either line. Prints the total vol, which must be 1, and c. */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int read_q(const char *line, const char *key, mpq_t out) {
  size_t k = strlen(key);
  if (strncmp(line, key, k)) return 0;
  const char *p = line + k; char *s = strdup(p); s[strcspn(s, " \n")] = 0;
  int ok = mpq_set_str(out, s, 10) == 0; free(s);
  if (ok) mpq_canonicalize(out);
  return ok;
}

int main(int argc, char **argv) {
  mpq_t vol, c, t; mpq_init(vol); mpq_init(c); mpq_init(t);
  size_t cap = 1 << 26; char *line = malloc(cap);
  for (int f = 1; f < argc; f++) {
    FILE *fp = fopen(argv[f], "r"); if (!fp) { perror(argv[f]); return 1; }
    int hv = 0, hc = 0;
    while (fgets(line, (int)cap, fp)) {
      const char *v = strstr(line, "vol = ");
      if (!hv && v && strstr(line, "exact time") && read_q(v, "vol = ", t)) { mpq_add(vol, vol, t); hv = 1; }
      else if (!hc && read_q(line, "c = ", t)) { mpq_add(c, c, t); hc = 1; }
    }
    fclose(fp);
    if (!hv || !hc) { fprintf(stderr, "incomplete shard: %s\n", argv[f]); return 2; }
  }
  printf("shards %d\nvol = ", argc - 1); mpq_out_str(stdout, 10, vol);
  printf("\nmass_is_one %d\n", mpq_cmp_ui(vol, 1, 1) == 0);
  printf("c_float %.15f\nc = ", mpq_get_d(c)); mpq_out_str(stdout, 10, c); printf("\n");
  return mpq_cmp_ui(vol, 1, 1) != 0;
}
