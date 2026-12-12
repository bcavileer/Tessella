/* Calls each generator repeatedly so Valgrind can show whether memory accumulates.
 * Used by scripts/check-native-leaks.mjs. Usage: leak-driver GENERATOR COUNT */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int32_t tessella_run_penrose_p2(double, double, double, double, double, double, double);
int32_t tessella_run_penrose_p3(double, double, double, double, double, double, double);
int32_t tessella_run_penrose_p1(double, double, double, double, double, double);
int32_t tessella_run_periodic(double, double, double, double, double, double, double, double, double);
int32_t tessella_run_ammann_beenker(double, double, double, double, double);
void tessella_release(void);
int main(int argc, char **argv) {
  int n = atoi(argv[2]);
  for (int i = 0; i < n; i++) {
    int32_t len;
    if (strcmp(argv[1], "p2") == 0)
      len = tessella_run_penrose_p2(1000, 0, 7, -0.3, -0.3, 0.3, 0.3);
    else if (strcmp(argv[1], "p3") == 0)
      len = tessella_run_penrose_p3(1000, 0, 7, -0.3, -0.3, 0.3, 0.3);
    else if (strcmp(argv[1], "p1") == 0)
      len = tessella_run_penrose_p1(40, 4, -300, -300, 300, 300);
    else if (strcmp(argv[1], "periodic") == 0)
      len = tessella_run_periodic(9, 0, 1, -320, -240, 320, 240, 30, 50000);
    else if (strcmp(argv[1], "ammann") == 0)
      len = tessella_run_ammann_beenker(-320, -240, 320, 240, 30);
    else return 2;
    if (len <= 0) return 1;
    tessella_release();
    printf("    %s: %d/%d calls complete\n", argv[1], i + 1, n);
    fflush(stdout);
  }
  puts("done");
  return 0;
}
