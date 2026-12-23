#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int load_checkpoint(const char *path, unsigned long long shard,
                           unsigned long long count, unsigned long long span,
                           unsigned long long *next, unsigned long long *sum) {
  FILE *input = fopen(path, "r");
  if (input == NULL) {
    return 0;
  }
  unsigned long long saved_shard, saved_count, saved_span, saved_next, saved_sum;
  int fields = fscanf(input, "%llu %llu %llu %llu %llu", &saved_shard,
                      &saved_count, &saved_span, &saved_next, &saved_sum);
  int newline = fgetc(input);
  int trailing = fgetc(input);
  fclose(input);
  if (fields != 5 || newline != '\n' || trailing != EOF || saved_shard != shard ||
      saved_count != count || saved_span != span || saved_next > span) {
    fprintf(stderr, "selftest-shard: ignoring invalid checkpoint\n");
    return 0;
  }
  unsigned long long left = saved_next;
  unsigned long long right = saved_next == 0 ? 0 : saved_next - 1;
  if (left % 2 == 0) {
    left /= 2;
  } else {
    right /= 2;
  }
  unsigned long long expected = saved_next * (shard * span) + left * right;
  if (saved_sum != expected) {
    fprintf(stderr, "selftest-shard: ignoring checkpoint with inconsistent sum\n");
    return 0;
  }
  *next = saved_next;
  *sum = saved_sum;
  fprintf(stderr, "selftest-shard: resumed at %llu\n", saved_next);
  return 1;
}

static void save_checkpoint(const char *path, unsigned long long shard,
                           unsigned long long count, unsigned long long span,
                           unsigned long long next, unsigned long long sum) {
  size_t length = strlen(path) + 5;
  char *temporary = malloc(length);
  if (temporary == NULL) {
    fprintf(stderr, "selftest-shard: could not allocate checkpoint path\n");
    return;
  }
  snprintf(temporary, length, "%s.tmp", path);
  FILE *output = fopen(temporary, "w");
  if (output == NULL ||
      fprintf(output, "%llu %llu %llu %llu %llu\n", shard, count, span, next, sum) < 0 ||
      fflush(output) != 0 || fsync(fileno(output)) != 0) {
    fprintf(stderr, "selftest-shard: could not write checkpoint: %s\n", strerror(errno));
    if (output != NULL) {
      fclose(output);
    }
    unlink(temporary);
    free(temporary);
    return;
  }
  if (fclose(output) != 0 || rename(temporary, path) != 0) {
    fprintf(stderr, "selftest-shard: could not publish checkpoint: %s\n", strerror(errno));
    unlink(temporary);
  }
  free(temporary);
}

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
  if (argc < 4 || argc > 6) {
    fprintf(stderr, "usage: selftest-shard SHARD_ID SHARD_COUNT SPAN "
                    "[SLEEP_SECONDS [CHECKPOINT_DELAY_SECONDS]]\n");
    return 2;
  }
  unsigned long long shard = parse(argv[1], "shard id");
  unsigned long long count = parse(argv[2], "shard count");
  unsigned long long span = parse(argv[3], "span");
  unsigned long long pause = argc == 5 ? parse(argv[4], "sleep") : 0;
  unsigned long long checkpoint_delay = argc == 6 ? parse(argv[5], "checkpoint delay") : 0;
  if (shard >= count || span == 0) {
    fprintf(stderr, "selftest-shard: shard %llu is outside 0..%llu or span is 0\n", shard, count);
    return 2;
  }
  unsigned long long start = shard * span;
  unsigned long long next = 0;
  unsigned long long sum = 0;
  const char *checkpoint = getenv("SHARD_CHECKPOINT_FILE");
  int checkpointing = checkpoint != NULL && checkpoint[0] != '\0';
  if (checkpointing) {
    load_checkpoint(checkpoint, shard, count, span, &next, &sum);
  }
  unsigned long long chunk = span / 20;
  if (chunk == 0) {
    chunk = 1;
  }
  while (next < span) {
    unsigned long long end = next + chunk;
    if (end > span) {
      end = span;
    }
    for (unsigned long long i = next; i < end; ++i) {
      sum += start + i;
    }
    next = end;
    if (checkpointing) {
      save_checkpoint(checkpoint, shard, count, span, next, sum);
      if (checkpoint_delay > 0 && next < span) {
        sleep((unsigned int)checkpoint_delay);
      }
    }
  }
  fprintf(stderr, "selftest-shard: shard %llu summed %llu values\n", shard, span);
  if (pause > 0) {
    fprintf(stderr, "selftest-shard: sleeping %llu s\n", pause);
    sleep((unsigned int)pause);
  }
  printf("range %llu %llu\nsum %llu\n", start, start + span, sum);
  return 0;
}
