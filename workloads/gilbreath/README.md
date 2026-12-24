# Gilbreath workload

Programs for the Gilbreath research notes in
[`docs/research/gilbreath/`](../../docs/research/gilbreath/), grouped by topic:

| Folder | What |
|---|---|
| [`constants/`](constants/) | Exact cᵢ by sign cones (`gil.c`), shard sums (`sumq.c`), Monte Carlo (`mc/`), a pure-Python cross-check (`myci.py`) |
| [`phase-b/`](phase-b/) | The deep-row scan of the halved prime gaps (`blocks.c`, `deep_rows.py`), antidiagonal completeness (`antidiag.c`), antidiagonal sums (`sigma.c`), the mod-4 parity census (`modfour.c`) |
| [`phase-d/`](phase-d/) | Dense gap models and the spike's small part |
| [`phase-e/`](phase-e/), [`meteors/`](meteors/), [`certificate/`](certificate/), [`witness/`](witness/) | Smaller analyses and witness searches |

Build every C program locally with `make -C workloads/gilbreath all`.

## On the shard runner

This directory is a workload for the [shard runner](../../ops/README.md), which builds it with
the shared `ops/Dockerfile`.

- **`make install`** puts only the programs that a shard, validator or gate runs into the
  image: `blocks`, `antidiag`, `sigma`, `gil`, `gilx`, `sumq`, `mc` and `deep_rows.py`. The
  other programs and the Python analysis scripts are local tools, and their Python dependencies
  are not in the image: pycddlib for `myci.py` (pinned in [`requirements.txt`](requirements.txt)),
  numpy and scipy for `meteors.py`.
- **`make check`** runs [`tests/check_installed.py`](tests/check_installed.py) against the
  installed programs, in the image that is published. Its known answers come from brute-force
  references written separately from the C code ([`tests/reference.py`](tests/reference.py)) and
  from published exact values (c₂, c₃, c₄).
- **Run profiles** are in [`runs/`](runs/): `rehearsal.json` (rehearsed by CI on every build) and
  `deep-rows-1e12.json` (the 10¹² deep-row scan). See [`phase-b/README.md`](phase-b/README.md).
- [`build-packages.txt`](build-packages.txt) and [`runtime-packages.txt`](runtime-packages.txt)
  list the Ubuntu packages the installed programs need (GMP and OpenMP).

Tests:

```bash
python3 -B -m unittest discover -s workloads/gilbreath/tests
```

## Exact constants

[`constants/gil.c`](constants/gil.c) enumerates sign cones depth-first, using incremental double
description with integer rays and bitmask adjacency. It triangulates facets without rank
tests, applies the Stokes reduction to the x_j = 0 facets, uses mirror symmetry when SYM=1 is
set, and sums exactly with GMP.

    make -C workloads/gilbreath gil gilx
    SYM=1 workloads/gilbreath/gilx 6
    SYM=1 workloads/gilbreath/gilx 7 14 <task> <ntasks>
    workloads/gilbreath/gil 8 r 22 <seed>

det_exact falls back to Bareiss elimination in GMP when 128-bit arithmetic would
overflow (FORCE_MPZ=1 uses GMP everywhere, for testing), ray arithmetic is
overflow-checked, and the output reports DET_FALLBACKS and weighted_leaves (the
number of full-dimensional sign cones, mirror pairs counted twice). Ray sets are
512-bit masks (MAXR rays); depth 8 has leaf cones with more than 128 rays.

Resumable sharded runs on one machine:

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

[`constants/check_c8.py`](constants/check_c8.py) checks the finished c₈ run of 21 December. It
reads the audit summary written by the earlier shard runner, which main replaced.
