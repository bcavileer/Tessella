/* Calls each generator repeatedly so Valgrind can show whether memory accumulates.
 * Used by scripts/check-native-leaks.mjs. Usage: leak-driver rhombi|p2 COUNT */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int32_t tessella_run_rhombitrihexagonal(double, double, double, double, double);
int32_t tessella_run_penrose_p2(double, double, double, double, double, double, double);
void tessella_release(void);
int main(int argc, char **argv) {
  int n = atoi(argv[2]);
  for (int i = 0; i < n; i++) {
    int32_t len = strcmp(argv[1], "rhombi") == 0
      ? tessella_run_rhombitrihexagonal(-960, -540, 960, 540, 30)
      : tessella_run_penrose_p2(1000, 0, 7, -0.3, -0.3, 0.3, 0.3);
    if (len < 0) return 1;
    tessella_release();
  }
  puts("done");
  return 0;
}
