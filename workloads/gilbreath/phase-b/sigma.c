// Full antidiagonal sums sigma_n for the halved prime gaps, at sampled n (exact, no truncation).
// sigma_n = sum_{k=0}^{n-1} T(k, n-1-k), where T is the Gilbreath array of b_0..b_{n-1},
// b_i = (p_{i+1} - p_i)/2 over the odd primes. Perez Ibarra and Flores Rodriguez report
// sigma_n / n between 0.48 and 0.51 at seven sampled n below 10^9 (arXiv 2612.17568).
//
// Rows 0..K-1 are kept as 16-bit entries. Once a whole row is 0/1, later rows are computed as
// bitsets (|x - y| = x xor y on {0, 1}), so the cost is about n^2/128 word operations.
//
// Build: gcc -O3 -march=native -fopenmp sigma.c -o sigma -lm
// Run:   ./sigma n1 n2 ...      (each n is a number of half-gaps)
//        ./sigma --pick index n0,n1,...  (one list entry, for a shard)
//
// With SHARD_CHECKPOINT_FILE set, --pick saves the bitset phase there every
// SHARD_CHECKPOINT_SECONDS (the shard runner's interval; default 60, and 0 saves every
// 1024 rows for tests) and resumes from a valid saved state. The file holds n, the current
// row, the running sums and that row's bitset, with a checksum.
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef struct {
  int64_t n;
  int64_t sigma;
  int64_t bit_rows_from;
  int64_t ones_in_bit_part;
} Result;

static void die(const char *message) {
  fprintf(stderr, "sigma: %s\n", message);
  exit(1);
}

static uint16_t *gaps(int64_t n) {
  if (n < 1 || n > INT64_MAX - 1) die("n must be a positive integer");
  // Sieve far enough for n+1 odd primes.
  int64_t X = 64;
  for (;;) {
    if ((uint64_t)X > SIZE_MAX) die("sieve size exceeds address space");
    char *composite = calloc((size_t)X, 1);
    if (!composite) die("cannot allocate prime sieve");
    int64_t count = 0;
    for (int64_t i = 2; i * i < X; i++) {
      if (!composite[i]) {
        for (int64_t j = i * i; j < X; j += i) composite[j] = 1;
      }
    }
    for (int64_t i = 3; i < X; i++) if (!composite[i]) count++;
    if (count >= n + 1) {
      uint16_t *result = malloc(sizeof(*result) * (size_t)n);
      if (!result) die("cannot allocate half-gaps");
      int64_t previous = 0, index = 0;
      for (int64_t i = 3; i < X && index < n; i++) {
        if (!composite[i]) {
          if (previous) {
            int64_t gap = (i - previous) / 2;
            if (gap > UINT16_MAX) die("half-gap exceeds 16-bit representation");
            result[index++] = (uint16_t)gap;
          }
          previous = i;
        }
      }
      free(composite);
      if (index != n) die("prime sieve produced too few half-gaps");
      return result;
    }
    free(composite);
    if (X > INT64_MAX / 2) die("n exceeds supported sieve range");
    X *= 2;
  }
}

static const char checkpoint_magic[8] = {'S', 'I', 'G', 'M', 'A', 'C', 'K', '1'};

typedef struct {
  char magic[8];
  int64_t n, deep, row, total, ones, words;
} CheckpointHeader;

// FNV-1a over the header and bitset words; a torn or altered file fails the match.
static uint64_t fnv1a(uint64_t hash, const void *data, size_t size) {
  const unsigned char *bytes = data;
  for (size_t i = 0; i < size; i++) hash = (hash ^ bytes[i]) * UINT64_C(1099511628211);
  return hash;
}

static uint64_t checkpoint_hash(const CheckpointHeader *header, const uint64_t *bits) {
  uint64_t hash = fnv1a(UINT64_C(14695981039346656037), header, sizeof(*header));
  return fnv1a(hash, bits, sizeof(*bits) * (size_t)header->words);
}

static int64_t bit_words(int64_t length) { return (length + 63) / 64; }

static void save_checkpoint(const char *path, CheckpointHeader header, const uint64_t *bits) {
  size_t length = strlen(path) + 5;
  char *temporary = malloc(length);
  if (!temporary) {
    fprintf(stderr, "sigma: cannot allocate checkpoint path\n");
    return;
  }
  snprintf(temporary, length, "%s.tmp", path);
  uint64_t hash = checkpoint_hash(&header, bits);
  FILE *output = fopen(temporary, "wb");
  if (!output
      || fwrite(&header, sizeof(header), 1, output) != 1
      || fwrite(bits, sizeof(*bits), (size_t)header.words, output) != (size_t)header.words
      || fwrite(&hash, sizeof(hash), 1, output) != 1
      || fflush(output) != 0 || fsync(fileno(output)) != 0) {
    fprintf(stderr, "sigma: cannot write checkpoint: %s\n", strerror(errno));
    if (output) fclose(output);
    unlink(temporary);
    free(temporary);
    return;
  }
  if (fclose(output) != 0 || rename(temporary, path) != 0) {
    fprintf(stderr, "sigma: cannot publish checkpoint: %s\n", strerror(errno));
    unlink(temporary);
  }
  free(temporary);
}

// Returns the saved row's bitset (words + 1 entries, the last zero), or NULL for a fresh
// start. A missing or empty file is a fresh start; anything else invalid is reported.
static uint64_t *load_checkpoint(const char *path, int64_t n, CheckpointHeader *header) {
  FILE *input = fopen(path, "rb");
  if (!input) return NULL;
  uint64_t *bits = NULL, hash;
  const char *problem = NULL;
  memset(header, 0, sizeof(*header));
  size_t got = fread(header, 1, sizeof(*header), input);
  if (got == 0 && feof(input)) {
    fclose(input);
    return NULL;
  }
  int64_t length = 0;
  if (got != sizeof(*header)) {
    problem = "short header";
  } else if (memcmp(header->magic, checkpoint_magic, sizeof(checkpoint_magic))) {
    problem = "wrong format";
  } else if (header->n != n) {
    problem = "different n";
  } else if (header->deep < 0 || header->row <= header->deep || header->row >= n) {
    problem = "inconsistent header";
  } else if ((length = n - header->row, header->words != bit_words(length))
             || header->ones < 0 || header->ones > header->row - header->deep
             || header->total < header->ones) {
    problem = "inconsistent header";
  } else if (!(bits = calloc((size_t)header->words + 1, sizeof(*bits)))) {
    problem = "cannot allocate saved row";
  } else if (fread(bits, sizeof(*bits), (size_t)header->words, input) != (size_t)header->words
             || fread(&hash, sizeof(hash), 1, input) != 1 || fgetc(input) != EOF) {
    problem = "wrong size";
  } else if (hash != checkpoint_hash(header, bits)) {
    problem = "checksum mismatch";
  } else if (length % 64 && bits[header->words - 1] >> (length % 64)) {
    problem = "bits past the row end";
  }
  fclose(input);
  if (problem) {
    fprintf(stderr, "sigma: ignoring checkpoint (%s)\n", problem);
    free(bits);
    return NULL;
  }
  fprintf(stderr, "sigma: resumed at row %" PRId64 "\n", header->row);
  return bits;
}

static double checkpoint_interval(void) {
  const char *text = getenv("SHARD_CHECKPOINT_SECONDS");
  if (!text || !*text) return 60;
  char *end;
  errno = 0;
  double seconds = strtod(text, &end);
  if (errno || *end || !(seconds >= 0)) die("SHARD_CHECKPOINT_SECONDS must be a number >= 0");
  return seconds;
}

// Row 0 is b; row r+1 is |row r[c] - row r[c+1]|. sigma_n adds T(r, n-1-r), the last entry
// of each row. Rows are 16-bit until one is all 0/1, then bitsets for the rest.
static Result compute_sigma(int64_t n, const char *checkpoint) {
  double t0 = omp_get_wtime(), t1 = t0, t2 = t0;
  double interval = checkpoint ? checkpoint_interval() : 0;
  int64_t total = 0, length = n, row_index = 0, ones = 0, deep = -1, resumed_from = -1;
  uint64_t *current = NULL;
  CheckpointHeader saved;
  if (checkpoint && (current = load_checkpoint(checkpoint, n, &saved))) {
    deep = saved.deep;
    row_index = saved.row;
    total = saved.total;
    ones = saved.ones;
    length = n - row_index;
    resumed_from = row_index;
  } else {
    uint16_t *row = gaps(n);
    t1 = omp_get_wtime();
    // The 16-bit phase is short; only parallelize the quadratic bitset phase.
    for (;; row_index++) {
      total += row[n - 1 - row_index]; // T(row_index, n-1-row_index)
      int has_large = 0;
      for (int64_t c = 0; c < length; c++) has_large |= row[c] > 1;
      if (!has_large || length == 1) break;
      for (int64_t c = 0; c + 1 < length; c++) {
        int left = row[c], right = row[c + 1];
        row[c] = (uint16_t)(left > right ? left - right : right - left);
      }
      length--;
    }
    if (length > 1) {
      deep = row_index;
      current = calloc((size_t)bit_words(length) + 1, sizeof(*current));
      if (!current) die("cannot allocate bitset rows");
      for (int64_t c = 0; c < length; c++) {
        if (row[c]) current[c >> 6] |= UINT64_C(1) << (c & 63);
      }
    }
    free(row);
    t2 = omp_get_wtime();
  }

  if (current) {
    uint64_t *next = calloc((size_t)bit_words(length) + 1, sizeof(*next));
    if (!next) die("cannot allocate bitset rows");
    double last_save = omp_get_wtime();

    #pragma omp parallel
    {
    for (int64_t k = row_index + 1; k < n; k++) {
      int64_t new_length = n - k;
      int64_t new_words = bit_words(new_length);
      #pragma omp for schedule(static)
      for (int64_t i = 0; i < new_words; i++) {
        next[i] = current[i] ^ ((current[i] >> 1) | (current[i + 1] << 63));
      }
      #pragma omp single
      {
        if (new_length % 64) {
          next[new_words - 1] &= (UINT64_C(1) << (new_length % 64)) - 1;
        }
        next[new_words] = 0;
        uint64_t *swap = current;
        current = next;
        next = swap;

        int64_t column = n - 1 - k;
        int bit = (int)((current[column >> 6] >> (column & 63)) & 1);
        total += bit;
        ones += bit;

        if (checkpoint && k % 1024 == 0 && omp_get_wtime() - last_save >= interval) {
          CheckpointHeader header = {.n = n, .deep = deep, .row = k, .total = total,
                                     .ones = ones, .words = new_words};
          memcpy(header.magic, checkpoint_magic, sizeof(checkpoint_magic));
          save_checkpoint(checkpoint, header, current);
          last_save = omp_get_wtime();
        }
      }
    }
    }
    free(current);
    free(next);
  }
  // Timings go to stderr, which the shard runner keeps in the shard log. A resumed attempt
  // skips the sieve and 16-bit rows and times only the rows after resumed_from.
  char resumed[48] = "";
  if (resumed_from >= 0) snprintf(resumed, sizeof resumed, " resumed_from=%" PRId64, resumed_from);
  fprintf(stderr, "# sigma n=%" PRId64 " threads=%d%s sieve=%.1fs rows16=%.1fs bitset=%.1fs\n",
          n, omp_get_max_threads(), resumed, t1 - t0, t2 - t1, omp_get_wtime() - t2);
  return (Result){n, total, deep, ones};
}

static int64_t parse_integer(const char *text, int allow_zero) {
  if (!*text) die("empty integer argument");
  for (const char *digit = text; *digit; digit++) {
    if (*digit < '0' || *digit > '9') {
      fprintf(stderr, "sigma: invalid integer '%s'\n", text);
      exit(1);
    }
  }
  char *end;
  errno = 0;
  intmax_t value = strtoimax(text, &end, 10);
  if (errno || end == text || *end || value < (allow_zero ? 0 : 1) || value > INT64_MAX) {
    fprintf(stderr, "sigma: invalid integer '%s'\n", text);
    exit(1);
  }
  return (int64_t)value;
}

static void print_result(Result result) {
  printf("n %" PRId64 " sigma %" PRId64 " sigma/n %.5f bitRowsFrom %" PRId64
         " onesInBitPart %" PRId64 "\n",
         result.n, result.sigma, (double)result.sigma / result.n,
         result.bit_rows_from, result.ones_in_bit_part);
}

static void print_cpu_model(void) {
  FILE *cpuinfo = fopen("/proc/cpuinfo", "r");
  char line[256];
  if (!cpuinfo) return;
  while (fgets(line, sizeof line, cpuinfo)) {
    if (!strncmp(line, "model name", 10)) {
      char *value = strchr(line, ':');
      if (value) fprintf(stderr, "# cpu=%s", value + 2);
      break;
    }
  }
  fclose(cpuinfo);
}

static int pick(int argc, char **argv) {
  if (argc != 4) die("usage: sigma --pick index n0,n1,...");
  int64_t index = parse_integer(argv[2], 1);
  size_t list_length = strlen(argv[3]);
  if (!list_length || argv[3][0] == ',' || argv[3][list_length - 1] == ','
      || strstr(argv[3], ",,")) {
    die("n list must be comma-separated positive integers");
  }

  char *list = strdup(argv[3]);
  if (!list) die("cannot allocate pick list");
  int64_t *values = NULL;
  size_t count = 0;
  char *save = NULL;
  for (char *token = strtok_r(list, ",", &save); token; token = strtok_r(NULL, ",", &save)) {
    int64_t *grown = realloc(values, sizeof(*values) * (count + 1));
    if (!grown) die("cannot allocate pick list");
    values = grown;
    values[count++] = parse_integer(token, 0);
  }
  if (!count || (uint64_t)index >= count) die("pick index is outside the n list");
  for (size_t i = 0; i < count; i++) {
    for (size_t j = 0; j < i; j++) {
      if (values[i] == values[j]) die("n list must not contain duplicates");
    }
  }

  print_cpu_model();
  const char *checkpoint = getenv("SHARD_CHECKPOINT_FILE");
  Result result = compute_sigma(values[index], checkpoint && *checkpoint ? checkpoint : NULL);
  printf("# pick=%" PRIdMAX " n=%" PRId64 " list=%s\n", index, values[index], argv[3]);
  print_result(result);
  free(values);
  free(list);
  return fflush(stdout) == EOF ? 1 : 0;
}

int main(int argc, char **argv) {
  if (argc >= 2 && !strcmp(argv[1], "--pick")) return pick(argc, argv);
  if (argc < 2) die("usage: sigma n1 n2 ... | sigma --pick index n0,n1,...");
  for (int arg = 1; arg < argc; arg++) print_result(compute_sigma(parse_integer(argv[arg], 0), NULL));
  return fflush(stdout) == EOF ? 1 : 0;
}
