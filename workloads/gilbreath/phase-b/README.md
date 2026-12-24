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

The profile tests parse each command, validator and gate and check their shared
parameters, published prime counts, known σ answers, Spot capacity and
one-job-per-instance resource fit.

- [`antidiag-rehearsal.json`](../runs/antidiag-rehearsal.json): a four-shard
  antidiagonal run at 10¹⁰ with an interrupted first attempt for each shard.
- [`antidiag-1e13.json`](../runs/antidiag-1e13.json): 128 four-vCPU shards at
  10¹³, capped at 256 Spot vCPUs. Its preflight is shard 0 of 10,000, the
  range below 10⁹. One task of the densest production range peaked at 613 MB
  locally, so four concurrent tasks stay near 2.5 GB, inside the 4 GiB job.
- [`sigma-1e9.json`](../runs/sigma-1e9.json): σ₅₀₈₄₇₅₃₂ with three known-answer
  picks, one 16-vCPU Spot job per pick, a one-hour attempt timeout and
  checkpoints every minute. σ₁₀₀₀ is checked against the definition. σ at
  2 × 10⁶ and 4 × 10⁶ are regression values from the earlier single-threaded
  build; they test the parallel code where threads split real work, and their
  logged times show the instance speed.

## Antidiagonal shards

`antidiag --shard INDEX COUNT X K NTASK` owns antidiagonals whose last prime
is in `[floor(INDEX * X / COUNT), floor((INDEX + 1) * X / COUNT))`.
Shard zero checks the short startup antidiagonals separately; it must own
their last primes even if its first task ends before them. Task ranges are
reported as-is, including empty ranges. A complete shard exits successfully
regardless of the eventual mathematical verdict.

`antidiag-validate --x X --k K SHARD_OUT` checks the shard header, task
ranges, witnesses and totals. `antidiag-gate --x X --k K --shards COUNT
--expected-checked N --output PATH OUTS...` requires the full partition and
the independently known half-gap count `N`. It writes `CP`, `TOTAL`, and
`VERDICT` records. A successful gate means the report is valid, not that the
antidiagonals are all certified complete: "some antidiagonals undecided" is a
result and passes. "Truncation not valid: raise K" certifies nothing, so the
gate writes the report and then fails.

## Exact antidiagonal sums

`sigma n1 n2 ...` computes the exact sums for a list of half-gap counts.
Its bitset phase uses OpenMP when built with the workload Makefile.
`sigma --pick INDEX n0,n1,...` computes one list entry and emits a pick
header followed by its result, for use as a shard command. On stderr it
reports the CPU model, thread count and the time of each phase.
With `SHARD_CHECKPOINT_FILE` set, it saves the bitset phase there at the
runner's `SHARD_CHECKPOINT_SECONDS` interval (default 60; 0 saves every 1024
rows, for tests): n, the current row, the running sums and that row's
bitset (about n/8 bytes), with a checksum. A valid file for the same n
resumes at the saved row, skipping the sieve and 16-bit rows. A missing or
empty file starts fresh; any other invalid file is reported on stderr and
ignored. The output is the same either way. A resumed attempt adds
`resumed_from=ROW` to its timing line and times only the remaining rows, so
only attempts without it show the instance speed for the whole pick.
`sigma-validate --n n0,n1,... SHARD_OUT` checks that header and result.
`sigma-gate --n n0,n1,... --known N=SIGMA --output PATH OUTS...` requires
exactly one valid pick per list entry and checks the supplied known answers.

## The mod-4 parity census

`modfour X R [--corr] [--random SEED] [--quiet]` measures the parity triangle
of the primes mod 4, graded by correlation order. Its row 0 is one bit per odd
prime below `X`, set when that prime is 3 mod 4, and each later row is the
exclusive or of neighbours. By `halfGap_parity` and `halfGap_parity_two_point`
(proved in
[`GilbreathModFour.lean`](../../../proofs/Tessella/Proofs/Core/GilbreathModFour.lean))
this is the half-gap triangle's parity shifted one row, so its row `r` is a
correlation of order `2^popcount(r)` among the residues, and the rows `r = 2^m`
compare two primes. The census needs only the residues: no gaps, and no bound
on the largest gap.

Each row reports its density, the zero run from column 0, and the longest runs
of zeros and of ones, every run cut at the right edge; rows are then bucketed
by order. The runs of ones are the informative half, because
`zrun(r+1) = max(zrun(r), orun(r)) - 1` holds exactly. Excesses are measured
against the row's own density, since the density is where the known mod-4
biases live. `--corr` reports instead the two-point count at every separation,
not only the powers of two the triangle reaches. `--random SEED` substitutes
fair bits of the same length, as a control.

This is a local research tool: it has no shard, checkpoint or gate support,
and `make install` does not put it in the image. Findings are in
[note 24](../../../docs/research/gilbreath/24-mod-four-census.md); the
brute-force reference is `mod_four_census` and `mod_four_correlation` in
[`tests/reference.py`](../tests/reference.py), exercised by
[`tests/test_modfour_reference.py`](../tests/test_modfour_reference.py).

## Self-determining linear functionals

`functional X R K M [--head] [--shuffle SEED] [--row v0,v1,..] [--quiet]` asks
whether any linear functional of a window is closed under the difference step.
A weight vector `c` over `Z/M` of width `K` sends a row `x` and an offset `j` to
`F_j(x) = sum_i c_i * x_{j+i} (mod M)`, and is *self-determining* when the value
it takes on the next row is a function of the value it takes on this one. That
is the property that makes parity useful, asked of a linear form rather than of
a cellwise map: `cellwise_avatar_eq_parity` closes off cellwise avatars, and
[`GilbreathLinearAvatar.lean`](../../../proofs/Tessella/Proofs/Core/GilbreathLinearAvatar.lean)
closes off residue-determined linear weights, but neither speaks about a
functional of a whole window on entries that are bounded, as the real ones are.

The probe retires a weight at the first window where the map it would need
contradicts itself, and prints the survivors with the map they force, the
candidate and survivor counts, and `LONGEST`, the retired weight that lasted the
most windows. `LONGEST` is what makes a run with no survivor readable: a test
every weight fails in two windows says much less than one some weight survives
thousands of windows of.

`--head` tests only the window at offset 0, one constraint per row rather than
one per column, which is both the restriction the conjecture is about and the
slack version of the test. `--shuffle SEED` permutes row 0, keeping the multiset
of halved gaps and discarding their order. `--row` supplies row 0 directly,
which is how the probe is checked against a row whose survivors are known by
hand: below a constant row every entry is zero, so every weight survives.

This is a local research tool: it has no shard, checkpoint or gate support, and
`make install` does not put it in the image. Findings are in
[note 26](../../../docs/research/gilbreath/26-linear-functionals.md); the
brute-force reference is `self_determining_functionals` in
[`tests/reference.py`](../tests/reference.py), exercised by
[`tests/test_functional_reference.py`](../tests/test_functional_reference.py).
