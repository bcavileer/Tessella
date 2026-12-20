# Gilbreath workload

[`constants/gil.c`](constants/gil.c) enumerates sign cones depth-first, using incremental double description
with integer rays and bitmask adjacency. It triangulates facets without rank
tests, applies the Stokes reduction to the x_j = 0 facets, uses mirror
symmetry when SYM=1 is set, and sums exactly with GMP.

Build from the repository root with `make -C workloads/gilbreath gil gilx`.
Run either binary from the repository root:

    SYM=1 workloads/gilbreath/gilx 6
    SYM=1 workloads/gilbreath/gilx 7 14 <task> <ntasks>
    workloads/gilbreath/gil 8 r 22 <seed>

det_exact falls back to Bareiss elimination in GMP when 128-bit arithmetic would
overflow (FORCE_MPZ=1 uses GMP everywhere, for testing), ray arithmetic is
overflow-checked, and the output reports DET_FALLBACKS and weighted_leaves (the
number of full-dimensional sign cones, mirror pairs counted twice). Ray sets are
512-bit masks (MAXR rays); depth 8 has leaf cones with more than 128 rays.

Resumable sharded runs:

    make -C workloads/gilbreath sumq
    bash workloads/gilbreath/constants/run-shards.sh \
      workloads/gilbreath/gilx 8 20 2000 20 c8s
    workloads/gilbreath/sumq c8s/shard-*.out

The local runner uses `flock` to prevent simultaneous writers. It saves the
executable's SHA-256, depth, split level, shard count and arithmetic settings
in `.run-config` before starting. Rerunning with the same configuration skips
finished shards; the number of parallel jobs can change. Use a fresh directory
if the configuration differs or if old shard outputs have no `.run-config`.
A failed shard leaves `shard-<task>.err`.

## Deep-row scan

The Phase B prime-gap scan has a separate [shard and merge guide](phase-b/README.md),
including its 24-shard AWS Batch production configuration.

The AWS image build uses the shared `ops/Dockerfile`. This workload's
[Makefile](Makefile) builds and installs all topic tools; [build-packages.txt](build-packages.txt)
and [runtime-packages.txt](runtime-packages.txt) declare the workload-specific Ubuntu
dependencies, while [requirements.txt](requirements.txt) pins its Python dependency.
To build locally from the repository root:

    docker buildx build --platform linux/amd64 \
      --file ops/Dockerfile \
      --build-context workload=workloads/gilbreath \
      --tag shard-runner:gilbreath ops/

For AWS Batch setup and image publishing, see the
[shard runner runbook](../../ops/README.md) and select `gilbreath` when dispatching
the image build.
