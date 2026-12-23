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
`[A, B)`. `deep_rows.py` takes the scan's parameters (`--x`, `--rows`, `--checkpoints`
and `--half-gaps`, the published π(X) − 2) and checks the header and records against
them. `deep_rows.py validate-shard` requires `0 <= A < B <= half-gaps` and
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

The workload tests check the scanner's records against a brute force written
separately (`tests/reference.py`):

```bash
python3 -B -m unittest discover -s workloads/gilbreath/tests
```

## Runs on the shard runner

Each run is a profile in [`../runs/`](../runs/). The profile holds the scanner
command, the validator and the gate with the same scan parameters. A test
(`tests/test_workload.py`) checks that the three agree, and that the
half-gap count is the published π(X) − 2.

- [`rehearsal.json`](../runs/rehearsal.json): primes below 10⁹, 512 rows, 4
  shards of about 25 seconds on 2 vCPUs. CI rehearses it on every image build.
- [`deep-rows-1e12.json`](../runs/deep-rows-1e12.json): the 10¹² scan with
  4,096 rows as it ran on 22 December, 96 shards of 4 vCPUs (about 67 minutes
  each), about 1.5 × 10¹⁴ cell updates.

The gate writes `merged.txt`. See the [shard runner runbook](../../../ops/README.md)
for rehearsing, deploying, submitting, auditing and fetching a run.
