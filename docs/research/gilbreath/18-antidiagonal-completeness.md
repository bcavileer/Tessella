# Phase B: the admissible window is an interval below 10¹³

Measured 19 December 2026 with [`antidiag.c`](../../../workloads/gilbreath/phase-b/antidiag.c) and
[`sigma.c`](../../../workloads/gilbreath/phase-b/sigma.c). The criterion is proved in Lean in
`proofs/Tessella/Proofs/Core/GilbreathWindow.lean`.

## Summary

Take the Gilbreath array of halved odd-prime gaps, b_n = (p_{n+1} − p_n)/2 from 3, 5, 7, ….
After n half-gaps, the last right antidiagonal w = (w_0, …, w_{n−1}) has sum σ_n. A value v of
the next half-gap keeps the new left-diagonal entry at most 1 exactly when folding v through w
(x ↦ |x − w_r|, one entry at a time) ends at 0 or 1. Call the antidiagonal *complete* if these v
are exactly 0, 1, …, σ_n + 1, with no holes.

Findings:

1. **Every antidiagonal below 10¹² is complete.** All 37,607,912,016 of them, one per half-gap
   (π(10¹²) − 2). Perez Ibarra and Flores Rodriguez checked this to 10⁹ (arXiv 2612.17568,
   Remark 10.4(a)). This run goes 1,000 times higher, in 47 minutes on 20 threads. A later
   run extends it to all 346,065,536,837 below 10¹³ (see Results).
2. **The test is proved in Lean.** Completeness is equivalent to the one-pass test
   w_r ≤ 1 + Σ_{i>r} w_i for every r (Muney's Theorem 20, their Proposition 2.3):
   `complete_iff`. The fold computes the new left-diagonal entry (`fold_antidiag`), and
   checking only the first K rows is justified once row K − 1 has no entry above 1
   (`test_append`).
3. **The first 1,024 rows alone leave a wide margin, slowly shrinking.** Dropping everything
   below row 1,024, the least margin 1 + Σ_{i>r} w_i − w_r over entries w_r ≥ 2 is about 360 near
   10⁹, about 310 near 10¹⁰ and about 255 near 10¹². The largest truncated antidiagonal sum grows
   from about 13,000 to about 51,000 (the latter right after the gap of 540 at 738,832,927,927).
4. **σ_n/n is close to 1/2.** Exactly computed at n = 10⁴ … 10⁷ it stays between 0.4988 and
   0.5021, and 0.49999 at n ≈ 3.2 × 10⁷. Almost all of σ_n comes from the deep rows, where every entry is 0 or 1 and about half
   are 1. That is why completeness is easy at large n: the true margin is about n/2, against
   gaps of a few hundred. The real content is at small n and in the truncated margin above.

## Setting and conventions

Perez Ibarra and Flores Rodriguez use the top row a_j = (p_{j+3} − p_{j+2})/2 − 1 (Chase–Hunter–Tao's
normalization), which is b_j − 1. Every row below the top is the same in both arrays, so only
the top entry w_0 of each antidiagonal differs by 1. On b the test is exactly the "stronger"
check their program ran (w_0 replaced by w_0 + 1), so completeness here implies theirs. In their
units the window reads q ≤ p_{n+2} + 2σ_n + 4 for the next odd q.

Gilbreath's conjecture is that b's left diagonal stays in {0, 1}: row k ≥ 2 of the prime
triangle, from column 1 on, is twice row k − 2 of b's array, and the prime triangle's first
column is |1 − 2·b-entry|.

## Method

`antidiag.c` streams the primes in 4,000 value ranges (each re-sieves 400,000 values before its
start for warm-up), keeps the first K = 1,024 rows, and checks the test for each antidiagonal
in row order: with prefix sums P, the test is max_r (P_{r−1} + 2w_r) ≤ 1 + P_{n−1}, and entries
0 and 1 always pass, so only entries ≥ 2 enter the maximum. Every row is SIMD over 16,384
antidiagonals at a time. It also records the largest entry of row K − 1 over all columns (must be
≤ 1 for the truncation to be rigorous) and the deepest row with an entry above 1.

Checks before any number was used:

- `./antidiag --reference 1500` computes every admissible set by brute force (all v up to
  σ + 4) over the first 1,500 half-gaps and compares with the test: no mismatch.
- On 2,000,000 random short antidiagonals (entries up to 11, last entry 0 or 1), the test and
  brute-force completeness agreed every time, including 0 cases of either error. This is the
  equivalence the Lean file proves.
- The counts of checked antidiagonals equal the half-gap counts of `blocks.c` (50,847,532 at
  10⁹, 455,052,509 at 10¹⁰, 4,118,054,811 at 10¹¹), and the deepest row with an entry above 1
  is one less than `blocks.c`'s collapse row D_s at every shared checkpoint (246/247, 327/328,
  415/416).
- The 10⁹ result is the same with 200 and 37 tasks.
- `sigma.c` agrees with a naive Python triangle at n = 300, 1,500 and 3,000.

## Results

| Below | Antidiagonals | Undecided | Row K − 1 max | Deepest row with entry ≥ 2 | Least truncated slack (n > 10⁶) | Time |
|---|---:|---:|---:|---:|---:|---:|
| 10⁹ | 50,847,532 | 0 | 1 | 246 | 358 | 3.7 s |
| 10¹⁰ | 455,052,509 | 0 | 1 | 327 | 313 | 31 s |
| 10¹² | 37,607,912,016 | 0 | 1 | 479 | 253 | 2,837 s |
| 10¹³ | 346,065,536,837 | 0 | 1 | 633 | 179 | 470 vCPU-h |

The deepest row with an entry ≥ 2 below 10¹² is 479 (it was 415 below 10¹¹, 461 below
1.5 × 10¹¹ and 479 from 5 × 10¹¹ on), so K = 1,024 has plenty of room. Below 10¹³ it is 633:
500 from 1.5 × 10¹², 587 from 2.75 × 10¹² and 633 from 7.26 × 10¹².

**To 10¹³** (24 December). Every antidiagonal below 10¹³ is complete: 346,065,536,837 of
them, π(10¹³) − 2. The run had 128 shards on AWS Batch (Spot, 4 vCPUs each, profile
[`antidiag-1e13.json`](../../../workloads/gilbreath/runs/antidiag-1e13.json)), 51–62 minutes
each, about 470 vCPU-hours in all. Each shard passed the validator and the gate's merge passed;
both were rerun independently over the 128 shard outputs with the same result, byte for byte.
The values below 10¹² agree with the 10¹² run (deepest row 461 at 2.5 × 10¹¹ and 479 at
5 × 10¹¹). The least truncated slack (n > 10⁶) falls to 179, at p = 7,177,162,613,051, next to the
largest truncated sum, 97,212, and the deepest row's jump to 633: one large gap near
7.177 × 10¹² sets all three. Elsewhere the per-segment minimum stays between 191 and 261.

σ_n/n, exact (full antidiagonal):

| n | σ_n | σ_n/n | first row with all entries ≤ 1 |
|---:|---:|---:|---:|
| 10,000 | 5,017 | 0.50170 | 64 |
| 31,623 | 15,773 | 0.49878 | 86 |
| 100,000 | 50,065 | 0.50065 | 96 |
| 316,228 | 158,759 | 0.50204 | 126 |
| 1,000,000 | 501,060 | 0.50106 | 146 |
| 3,162,278 | 1,580,539 | 0.49981 | 161 |
| 10,000,000 | 5,003,982 | 0.50040 | 174 |
| 31,622,777 | 15,810,977 | 0.49999 | 247 |

Perez Ibarra and Flores Rodriguez give 0.48 to 0.51 at seven n between 2,458 and 27,994; these
values extend that to 3.2 × 10⁷ and narrow it. (A run at n = 50,847,532, the 10⁹ endpoint, was stopped unfinished.)

## What it means

Completeness for all n is a strengthening of Gilbreath's conjecture (the actual next half-gap is
one admissible value; completeness says every value up to σ_n + 1 is), as their Remark 10.5(b)
notes; V. Granville's Conjecture 5.1 (arXiv 2607.04166) predicts the window is an interval of
length about n. Both now hold for every odd prime below 10¹².

The data also say where the difficulty is not. Once σ_n ≈ n/2 the test passes with margin
about n/2 at the top of the antidiagonal, and the deep part never fails because its entries are 0
or 1. Any failure would have to come at small n, or from a large entry near the top of the
antidiagonal against a short sum of the entries below it, which is exactly what the
truncated slack measures. That slack is still about 250 at 10¹² and decreasing slowly, by
roughly 35 per factor of 10.

## Not done

- A proof that σ_n ≥ cn for the primes is out of reach; the Granville-model result has
  σ_n ≥ cn/log n.

## Reproduce

The range scan exits successfully only if it certifies every antidiagonal.
An invalid truncation or any undecided antidiagonal produces a nonzero exit.

    gcc -O3 -march=native -fopenmp workloads/gilbreath/phase-b/antidiag.c -o antidiag -lm
    ./antidiag --reference 1500
    ./antidiag 1000000000000 1024 4000 > antidiag-1e12.txt
    gcc -O3 -march=native workloads/gilbreath/phase-b/sigma.c -o sigma -lm
    ./sigma 10000 31623 100000 316228 1000000 3162278 10000000
