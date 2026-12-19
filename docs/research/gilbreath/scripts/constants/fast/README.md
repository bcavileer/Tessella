# Fast exact Gilbreath constants (prototype)

gil.c enumerates sign cones depth-first, using incremental double description
with integer rays and bitmask adjacency. It triangulates facets without rank
tests, applies the Stokes reduction to the x_j = 0 facets, uses mirror
symmetry when SYM=1 is set, and sums exactly with GMP.

    gcc -O2 -march=native -DEXACT -o gilx gil.c -lgmp   # exact
    gcc -O2 -march=native -o gil gil.c                  # float only
    SYM=1 ./gilx 6                     # whole run
    SYM=1 ./gilx 7 14 <task> <ntasks>  # split by subtree at node 14; add up the printed c and vol
    ./gil 8 r 22 <seed>                # timing sample: random 22-sign prefix, full subtree below

c7.txt holds the exact c_7 (exponential mass exactly 1, 2301 CPU-seconds).
Before running c_8, add a GMP fallback in det_exact. It currently exits on
int128 overflow.
