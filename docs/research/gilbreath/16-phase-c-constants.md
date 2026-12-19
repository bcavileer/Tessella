# Phase C: realizability, the c₇ recheck, c₈ and the decay of cᵢ

Work of 19 December 2026. Programs: [`scripts/constants/fast/`](scripts/constants/fast/)
(`gil.c`, `run-shards.sh`, `sumq.c`) and [`scripts/constants/mc/mc.c`](scripts/constants/mc/mc.c).
Lean: `proofs/Tessella/Proofs/Core/GilbreathSignPatterns.lean`.

cᵢ is the expected apex of a depth-i difference triangle over i + 1 independent Exp(1) inputs
(OEIS A397880/A395556, numerators and denominators).

## Every sign pattern occurs (proved)

A depth-n triangle makes n(n+1)/2 comparisons. Fixing the winner of each one gives a sign
cone on which the apex is one linear form. Ross's data file called some cones infeasible from
depth 5, and [note 09](09-ross-constants.md) found by exhaustive count that none are through
depth 6. The question was whether all 2^(n(n+1)/2) cones are full-dimensional for every n.

**Theorem** (`every_sign_pattern_occurs`, Lean, standard axioms only). For every n and every
sign pattern σ there are natural-number inputs a₀, …, aₙ whose triangle realizes σ with
strict inequalities at all n(n+1)/2 comparisons.

The proof is short. Once the signs are fixed, each entry equals the entry to its right plus
or minus the entry below it, so the whole triangle is a linear function of its right edge. Put
M^(n−k) on row k of the right edge, with M = 2n + 1. By induction from the bottom, every entry
of row k is within 2r·M^(n−k−1) of M^(n−k), where r ≤ n is its distance from the right end,
so it is positive. The difference of two neighbours is then ± the positive entry below them,
with the chosen sign. Strict inequalities make the cone open, hence full-dimensional.

Consequences:

- The sign-cone method cannot be pruned: every one of the 2^(n(n+1)/2) cones contributes. This
  confirms the plan correction in note 09 and note 13's observation, now for all n.
- The apex has exactly that many linear pieces on the cones, so any exact algorithm that works
  piece by piece visits 2^(n(n+1)/2) pieces (up to mirror symmetry).

The exact runs below also count full-dimensional cones (`weighted_leaves`): 8, 64, 1,024,
32,768, 2,097,152 and 268,435,456 at depths 2–7, which equals 2^(n(n+1)/2) every time, as the
theorem says.

## c₂–c₇ rechecked; GMP fallback

`gil.c` computed determinants in 128-bit integers and exited on overflow. It now falls back
to Bareiss elimination in GMP (`det_mpz`) and counts the fallbacks. Ray arithmetic is also
overflow-checked. `FORCE_MPZ=1` takes the GMP path everywhere; at depth 6 it gives the same
c₆ (identical SHA-256 of the printed fraction) in 31 s against 20 s.

| depth | result | check |
| --- | --- | --- |
| 2 | 7/9 | matches CHT |
| 3 | 227/288 | matches CHT |
| 4 | 778959731701/1447295850000 | matches Ross and note 09 |
| 5 | 32-digit/32-digit fraction | matches Ross and note 09 |
| 6 | 153-digit/154-digit fraction | matches OEIS A397880 |
| 7 | 473-digit/474-digit fraction, 0.491265850785812 | identical to `c7.txt`; mass exactly 1 |

The c₇ rerun used 80 shards on 20 threads (5.5 min wall, 98 core-minutes), and sharding is
checked: the 16-shard sum of c₆ equals the single run. No determinant needed the GMP path at
depths ≤ 7.

OEIS A397880 and A395556 (last revised 28–29 July 2026) stop at n = 6. The two other
public constants projects stop earlier: kn1026/gilbreath-lab's latest commit (1 Aug 2026,
cf99bf7) is "exact c4 certified", and michaelmross/Gilbreath (17 Aug 2026, 0e64bed) has
c₄–c₆; neither repository mentions c₇. A web search found no c₇ either. So c₇ is
unpublished as far as we found (checked 19 Dec 2026). Submitting it is the user's decision.

## c₈

Sampling 20 random 24-sign prefixes at depth 8 gives 0.16 s per prefix subtree, so about 750
core-hours without symmetry and about 420 with it (note 13 estimated 430). The real shards are
slower; see the status below. The run is split
into 2,000 round-robin shards at DFS level 20, each written to its own file, so it resumes
after an interruption: rerun `run-shards.sh` and finished shards are skipped. `sumq` adds the
exact shard results and checks that the total mass is exactly 1.

    SYM=1 run-shards.sh ./gilx 8 20 2000 20 c8s     # about 1.5 to 2 days on 20 threads
    ./sumq c8s/shard-*.out

Status. The first attempt (19 Dec 2026, 05:58 UTC) failed: `gil.c` kept each leaf's rays in a
128-bit mask, and at depth 8 some leaf cones have more than 128 rays (129 to 135 seen). Nine
shards stopped with "too many rays" after hours of work; they wrote no output, so no wrong number
was produced. One shard (task 5) finished correctly: 1,746 CPU-seconds for 18.3 million leaves,
223 million simplices, no GMP fallbacks, a 1,290-digit numerator, 0.12% of the total mass.

The masks are now 512 bits, the most rays a node can hold (`MAXR`), so that failure cannot recur.
With the new build c₃–c₆ and the 80-shard c₇ are bit-identical to before (c₇: 6 min 39 s wall,
119 CPU-minutes, 0 fallbacks). `run-shards.sh` now keeps a failed shard's stderr and reports
it. The run restarted at 08:50 UTC, keeping shard 5, and was stopped at 15:10 UTC with no
further shard finished: it shared the 20 cores with higher-priority Phase B runs, so each
running shard had received only a fraction of a core. c₈ was not obtained. The one finished
shard is kept as [`scripts/constants/fast/c8-shard-00005.out`](scripts/constants/fast/c8-shard-00005.out);
copied into a fresh output directory it is skipped by `run-shards.sh`, so a rerun on a machine
that can give it about 650–950 core-hours starts from 1,999 shards.

Cost. On sampled subtrees of 65,536 to 1,048,576 leaves the exact build costs a steady 2.0 times
the floating-point build (43 to 67 µs per leaf against 21 to 33). The exact sums do not slow down
as the subtree grows. Shard 5 ran at 95 µs per leaf while sharing the machine. That puts
the whole run at roughly 650 to 950 core-hours, about 1.5 to 2 days on these 20 threads.
Since the geometry alone is half the cost, a faster exact sum would save at
most a factor of 2.

## Decay of cᵢ

`mc.c` estimates cᵢ for every i ≤ D at once: each batch draws W + D Exp(1) inputs, runs D
difference steps in place, and records the mean of the first W entries of each row. Batches
are independent, so the standard error comes from the spread of batch means. Against the exact
values (2,000 batches, W = 4,096) it gives c₂ … c₇ within 1.3 standard errors, including
c₇ = 0.49158 ± 0.00059 against the exact 0.491266.

A first version seeded batch b with an offset of b steps of the generator, so batch b + 1
reused batch b's numbers shifted by one. That made the batches nearly identical and gave
c₁ ≈ 0.96 with tiny error bars. Seeds are now hashed. `dense.c` (Phase D) had the same pattern
and was fixed the same way before any run.

Run: D = 16,384, W = 65,536, 30,040 batches (about 15 core-hours). Output:
[`scripts/constants/mc/mc-d16384-w65536-b30040.txt`](scripts/constants/mc/mc-d16384-w65536-b30040.txt);
fits by [`decay.py`](scripts/constants/mc/decay.py).

| i | i·cᵢ | | i | i·cᵢ | | i | i·cᵢ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 16 | 2.6021 ± 0.0002 | | 15 | 4.1720 ± 0.0006 | | 12 | 2.6599 ± 0.0002 |
| 64 | 3.1500 ± 0.0006 | | 63 | 7.741 ± 0.003 | | 48 | 3.0328 ± 0.0005 |
| 256 | 3.4065 ± 0.0016 | | 255 | 13.105 ± 0.012 | | 192 | 3.3533 ± 0.0013 |
| 1024 | 3.660 ± 0.004 | | 1023 | 20.73 ± 0.05 | | 768 | 3.591 ± 0.003 |
| 4096 | 4.081 ± 0.010 | | 4095 | 30.65 ± 0.16 | | 3072 | 3.976 ± 0.008 |
| 8192 | 4.344 ± 0.015 | | 8191 | 36.32 ± 0.28 | | 6144 | 4.230 ± 0.013 |
| 16384 | 4.663 ± 0.024 | | 16383 | 42.43 ± 0.46 | | 12288 | 4.526 ± 0.020 |

(Columns: i = 2ᵏ, 2ᵏ − 1 and 3·2ᵏ.)

Findings:

1. **i·cᵢ along powers of two is not settling.** From i = 256 on, its increase per doubling grows:
   0.11, 0.14, 0.18, 0.24, 0.26, 0.32. Over i = 256 … 16384 neither a + b log i
   (χ²/dof = 145) nor a·i^e (χ²/dof = 102) fits; a quadratic in k = log₂ i does
   (i·cᵢ ≈ 3.97 − 0.230 k + 0.0199 k², χ²/dof = 1.0). At i = 16384 the local exponent
   d log(i·cᵢ)/d log i is about 0.10 and rising. So at reachable depths the data are not
   approaching C/i, and they curve upward faster than the (a + b log i)/i read off Ross's
   data in note 09. Chase–Hunter–Tao's tentative 1/i rate would need a long transient.
   Nothing here contradicts their proven Σ cᵢ ≥ log(n + e), and nothing here shows cᵢ → 0
   fails: cᵢ is still decreasing (c₁₆₃₈₄ ≈ 2.85 × 10⁻⁴).
2. **The binary digit sum does not set the prefactor.** Ross models cᵢ ≈ C·λ^(s₂(i))/i with
   λ ≈ 1.14–1.20. But i = 3·2ᵏ (digit sum 2) and i = 2ᵏ (digit sum 1) give the same i·cᵢ to within
   1%: 4.526 at 12,288 against about 4.53 interpolated between 8,192 and 16,384, and the same
   holds from i ≈ 200 up. Meanwhile i = 2ᵏ − 1 (digit sum k) grows like i^0.27–0.31.
   Whatever controls the size, it is not s₂(i) alone; the run of trailing 1s is a candidate,
   not tested here.
3. **Agreement with Ross's shipped batches.** Recomputed from his `ci_batches_width8192.npy`
   (48 batches) and `ci_batches_width4096.npy` (96 batches), his per-depth means agree with ours
   within 1σ for every i ≤ 33. At i = 1024 his width-8192 file gives 3.88 ± 0.08 against our
   3.660 ± 0.004 (2.8σ), and his width-4096 file gives 3.72 ± 0.06 (1σ). The 1024 entry in note
   09's table is the width-8192 value.

An independent brute-force check (each sample its own fresh inputs, a different generator)
gives 15·c₁₅ = 4.1717 ± 0.0019 and 16·c₁₆ = 2.6040 ± 0.0012 from 2 × 10⁷ samples, matching the
table.
