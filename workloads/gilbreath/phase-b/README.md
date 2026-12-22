# Deep-row scan

`blocks.c` scans the triangle of halved prime gaps. Its input is the sequence
of odd-prime half-gaps below `X`; each later row is formed by adjacent absolute
differences. The scanner records per-row maxima, zero runs and `{0, d}` spans,
plus checkpoint statistics. [`blocks.c`](./blocks.c) is workload code.
Each `N_s(k)` line counts windows in the row prefixes ending at that
checkpoint; a `{0, d}` stretch that crosses a prefix boundary is clipped
there rather than counted through its later end.

## Shard and merge contract

`blocks --shard INDEX COUNT ...` assigns each shard a disjoint interval of
starting columns. It reads a warm-up and right-hand halo, so rows and runs
crossing an interval boundary are calculated without gaps or double-counting.
A shard does not sieve the whole range to find its place. It takes the number
of odd primes below its first range, below `X` and below each checkpoint from
the Lucy–Hedgehog prime-counting formula, and sieves only the ranges it reads.
Before scanning it checks the formula against those sieved counts wherever they
meet: the formula's anchor plus the sieved ranges must reproduce every
checkpoint the shard's ranges reach, the total when it holds the last range,
and zero when it holds the first. Any disagreement prints `count mismatch` and
exits nonzero, so the shard fails without writing records.

Each shard emits the usual scanner records plus the header
`# shard=INDEX shards=COUNT columns=A..B`: it owns the 0-based half-gap columns
`[A, B)`. `deep_rows.py validate-shard` requires `0 <= A < B <= half-gaps` and
every reported witness column (1-based) to lie in `A+1..B`, so the declared
interval must agree with the records. `merge-shards` requires shard 0 to start
at 0, each shard to start where the previous one ends, and the last to end at
the half-gap count. Shard 0's start needs no formula, so this chain also
catches a formula error that a single shard's own checks cannot see, such as
one that shifts its anchor and total equally. The merge then combines
the additive window counts and takes the maxima across shards, and validates
the merged output. Equal witnesses
are resolved by a stable row/value/column ordering, independent of thread and
shard scheduling.

The scanner is built into the image from this source, not downloaded or
compiled by the Batch worker. To build all Gilbreath C programs locally from
the repository root:

```bash
make -C workloads/gilbreath all
```

Run the focused Python and fake-S3 integration tests:

```bash
python3 -B -m unittest discover \
  -s workloads/gilbreath/tests -p 'test_*.py'
```

## Production run

The production run uses 24 independent shards, 4 vCPUs and 6,144 MiB per
shard. This requests 96 Spot vCPUs total. The Batch job definition retries
interrupted/infra-failed array children; only the affected shard restarts.
Follow the [AWS Batch runner guide](../../../ops/README.md) for stack setup,
image publication, auditing and teardown. Use these workload-specific values
when creating the run:

```bash
SHARD_CMD='bash /opt/workload/bin/deep-rows.sh run full {shard_id} 24'
SHARD_VALIDATE_CMD='python3 /opt/workload/bin/deep_rows.py validate-shard --stage full "$SHARD_OUT"'
N_SHARDS=24
MAX_VCPUS=96
JOB_VCPUS=4
JOB_MEMORY_MIB=6144
GATE_CMD='python3 /opt/workload/bin/deep_rows.py merge-shards --stage full --output {result_dir}/merged.txt {outs}'
SKIP_EXACT_GATES=true
```

Deploy with those `GateCommand`/`SkipExactGates` values, create the manifest
with the command template and shard count, then submit the array with
`JOB_VCPUS`, `JOB_MEMORY_MIB`, and `SHARD_VALIDATE_CMD` exported. The finalize
job audits all 24 checksum sidecars, merges the shards, validates the merged
output, and publishes it as `$S3_BASE/result/merged.txt`. It contains the full
4,096-row summary; `fetch_results` downloads it into the ignored run folder.
The scanner's workload is about `4.1 × 10^9` half-gaps times
4,096 rows, approximately `1.7 × 10^13` cell updates.

The [10¹² plan](e12-plan.md) runs the same scan with the `e12` stage: 96 shards, about
1.5 × 10¹⁴ cell updates.
