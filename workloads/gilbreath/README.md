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

[c7.txt](../../docs/research/gilbreath/scripts/constants/fast/c7.txt) holds the
exact c_7 (exponential mass exactly 1, 2301 CPU-seconds).

det_exact falls back to Bareiss elimination in GMP when 128-bit arithmetic would
overflow (FORCE_MPZ=1 uses GMP everywhere, for testing), ray arithmetic is
overflow-checked, and the output reports DET_FALLBACKS and weighted_leaves (the
number of full-dimensional sign cones, mirror pairs counted twice). Ray sets are
512-bit masks (MAXR rays); depth 8 has leaf cones with more than 128 rays.

Resumable sharded runs:

    gcc -O2 -o sumq sumq.c -lgmp
    ./run-shards.sh ./gilx 8 20 2000 20 c8s   # gilx depth splitLevel ntask jobs outdir
    ./sumq c8s/shard-*.out                      # exact sum; exits non-zero unless mass is 1

The local runner uses `flock` to prevent simultaneous writers. It saves the
executable's SHA-256, depth, split level, shard count and arithmetic settings
in `.run-config` before starting. Rerunning with the same configuration skips
finished shards; the number of parallel jobs can change. Use a fresh directory
if the configuration differs or if old shard outputs have no `.run-config`.
A failed shard leaves `shard-<task>.err`.

The AWS image build uses the shared `ops/Dockerfile`. This workload's
[Makefile](Makefile) installs `gilx` and `sumq`; [build-packages.txt](build-packages.txt)
and [runtime-packages.txt](runtime-packages.txt) declare the workload-specific Ubuntu
dependencies. To build locally from the repository root:

    docker buildx build --platform linux/amd64 \
      --file ops/Dockerfile \
      --build-context workload=workloads/gilbreath \
      --tag shard-runner:gilbreath ops/

For AWS Batch setup and image publishing, see the
[shard runner runbook](../../ops/README.md) and select `gilbreath` when dispatching
the image build.
