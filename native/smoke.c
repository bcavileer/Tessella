/*
 * Native smoke test for native/bridge.c. Prints the length and a checksum of
 * each result so scripts/smoke-native-bridge.sh can compare them with the
 * Lean benchmark executable on the same inputs.
 *
 *   smoke rhombi MINX MINY MAXX MAXY TILESIZE
 *   smoke p2 SCALE ROTATION_STEPS DEPTH MINX MINY MAXX MAXY
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int tessella_init(void);
int32_t tessella_run_rhombitrihexagonal(double, double, double, double, double);
int32_t tessella_run_periodic(double, double, double, double, double, double,
                              double, double);
int32_t tessella_run_ammann_beenker(double, double, double, double, double);
int32_t tessella_run_penrose_p2(double, double, double, double, double, double,
                                double);
int32_t tessella_run_penrose_p3(double, double, double, double, double, double,
                                double);
const double *tessella_result(void);
void tessella_release(void);

static double arg(char **argv, int index) { return strtod(argv[index], NULL); }

static void report(const char *kind, int32_t length) {
  const double *values = tessella_result();
  int tiles = 0;
  double checksum = 0.0;
  for (int32_t offset = 0; offset < length;) {
    int count = (int)values[offset + 1];
    for (int i = 0; i < 2 * count; i++) checksum += values[offset + 2 + i];
    offset += 2 + 2 * count;
    tiles++;
  }
  printf("{\"kind\":\"%s\",\"floats\":%d,\"tiles\":%d,\"checksum\":%.9f}\n", kind,
         (int)length, tiles, checksum);
}

int main(int argc, char **argv) {
  if (argc == 7 && strcmp(argv[1], "ammann") == 0) {
    int32_t length = tessella_run_ammann_beenker(arg(argv, 2), arg(argv, 3),
                                                  arg(argv, 4), arg(argv, 5),
                                                  arg(argv, 6));
    if (length == -1) return 1;
    report("ammann", length);
    tessella_release();
    return 0;
  }
  if (argc == 10 && strcmp(argv[1], "periodic") == 0) {
    int32_t length = tessella_run_periodic(
        arg(argv, 2), arg(argv, 3), arg(argv, 4), arg(argv, 5), arg(argv, 6),
        arg(argv, 7), arg(argv, 8), arg(argv, 9));
    if (length == -1) return 1;
    report("periodic", length);
    tessella_release();
    return 0;
  }
  if (argc == 7 && strcmp(argv[1], "rhombi") == 0) {
    int32_t length = tessella_run_rhombitrihexagonal(arg(argv, 2), arg(argv, 3),
                                                     arg(argv, 4), arg(argv, 5),
                                                     arg(argv, 6));
    if (length < 0) return 1;
    report("rhombi", length);
    tessella_release();
    return 0;
  }
  if (argc == 9 && strcmp(argv[1], "p2") == 0) {
    int32_t length = tessella_run_penrose_p2(
        arg(argv, 2), arg(argv, 3), arg(argv, 4), arg(argv, 5), arg(argv, 6),
        arg(argv, 7), arg(argv, 8));
    if (length < 0) return 1;
    report("p2", length);
    tessella_release();
    return 0;
  }
  if (argc == 9 && strcmp(argv[1], "p3") == 0) {
    int32_t length = tessella_run_penrose_p3(
        arg(argv, 2), arg(argv, 3), arg(argv, 4), arg(argv, 5), arg(argv, 6),
        arg(argv, 7), arg(argv, 8));
    if (length < 0) return 1;
    report("p3", length);
    tessella_release();
    return 0;
  }
  fprintf(stderr, "usage: smoke periodic ID VARIANT PARAM MINX MINY MAXX MAXY TILESIZE\n"
                  "       smoke ammann MINX MINY MAXX MAXY TILESIZE\n"
                  "       smoke rhombi MINX MINY MAXX MAXY TILESIZE\n"
                  "       smoke p2 SCALE ROTATION DEPTH MINX MINY MAXX MAXY\n");
  return 2;
}
