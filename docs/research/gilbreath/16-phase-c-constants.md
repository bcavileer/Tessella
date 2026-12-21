# Phase C: realizability, the c₇ recheck, c₈ and the decay of cᵢ

Work of 19–21 December 2026. Programs: [Gilbreath workload](../../../workloads/gilbreath/)
(`gil.c`, `run-shards.sh`, `sumq.c`) and [`mc.c`](../../../workloads/gilbreath/constants/mc/mc.c).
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
32,768, 2,097,152, 268,435,456 and 68,719,476,736 at depths 2–8, which equals 2^(n(n+1)/2)
every time, as the theorem says.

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
c₄–c₆; neither repository mentions c₇. A web search found no c₇ either. So c₇ and c₈ (below)
are unpublished as far as we found (checked 19 Dec 2026). Submitting them is the user's decision.

## c₈

**c₈ = 0.31679080508046709459916010717928110609…**, a fraction whose numerator and
denominator both have 5,019 digits (computed 21 December 2026). The denominator factors
completely into primes up to 13,669, beginning 2³⁵·3²⁶·5¹⁵·7¹³·11¹⁰; the numerator has no prime
factor below 1,000.

Checks:

- The 2,000 shards add up to total mass exactly 1, and they count 2³⁶ = 68,719,476,736
  full-dimensional cones, which is 2^(8·9/2) as the theorem above requires.
- No determinant needed the GMP fallback; the largest leaf cone had 224 rays (the masks hold 512).
- An independent Monte Carlo estimate (`mc`, D = 8, W = 65,536, 2,000,000 batches) gives
  0.3167935 ± 0.0000021, 1.3 standard errors from the exact value. The same run matches the exact
  c₂, c₃, c₄ and c₇ within 1.5 standard errors.
- c₈ < c₇, and 8·c₈ = 2.534, next to 16·c₁₆ = 2.602 in the table below.

Method. `gil.c` at depth 8 with mirror symmetry (`SYM=1`), split into 2,000 round-robin shards
at DFS level 20. `sumq` (or the shard runner's merge) adds the exact shard results. The whole
run took 1,056 core-hours, with each shard taking 19–45 minutes on one core. `gil.c` keeps each
leaf's rays in a 512-bit mask: at depth 8 some leaf cones have more than 128 rays, so an earlier
128-bit version stopped with an error and gave no value.

    SYM=1 ./gilx 8 20 <shard> 2000            # one shard; 0 ≤ shard < 2000
    python3 workloads/gilbreath/constants/check_c8.py summary.json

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

Run: D = 16,384, W = 65,536, 30,040 batches (about 15 core-hours); fits by
[`decay.py`](../../../workloads/gilbreath/constants/mc/decay.py).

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
