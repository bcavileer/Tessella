#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

static unsigned long long parse(const char *text, const char *name) {
  char *end = NULL;
  errno = 0;
  unsigned long long value = strtoull(text, &end, 10);
  if (errno != 0 || end == text || *end != '\0' || text[0] == '-') {
    fprintf(stderr, "selftest-shard: invalid %s: %s\n", name, text);
    exit(2);
  }
  return value;
}

int main(int argc, char **argv) {
  if (argc < 4 || argc > 5) {
    fprintf(stderr, "usage: selftest-shard SHARD_ID SHARD_COUNT SPAN [SLEEP_SECONDS]\n");
    return 2;
  }
  unsigned long long shard = parse(argv[1], "shard id");
  unsigned long long count = parse(argv[2], "shard count");
  unsigned long long span = parse(argv[3], "span");
  unsigned long long pause = argc == 5 ? parse(argv[4], "sleep") : 0;
  if (shard >= count || span == 0) {
    fprintf(stderr, "selftest-shard: shard %llu is outside 0..%llu or span is 0\n", shard, count);
    return 2;
  }
  unsigned long long start = shard * span;
  unsigned long long sum = 0;
  for (unsigned long long i = 0; i < span; ++i) {
    sum += start + i;
  }
  fprintf(stderr, "selftest-shard: shard %llu summed %llu values\n", shard, span);
  if (pause > 0) {
    fprintf(stderr, "selftest-shard: sleeping %llu s\n", pause);
    sleep((unsigned int)pause);
  }
  printf("range %llu %llu\nsum %llu\n", start, start + span, sum);
  return 0;
}
