# Phase D: dense random models

Simulations of 19 December 2026 with [`scripts/phase-d/dense.c`](scripts/phase-d/dense.c)
and [`scripts/phase-d/fit.py`](scripts/phase-d/fit.py). Output files are in
[`scripts/phase-d/data/`](scripts/phase-d/data/).

## Question

[Note 10](10-phase-d-after-pr-154.md) left this open: truth-mines PR 154 shows Gilbreath can
fail infinitely often for an adversarial independent model with gaps about n/2, but for dense,
natural models PR 154's dominance trick does not apply. Does failure for natural models start at
linear growth at all, and where?

## Models and method

The top row a₁, a₂, … is independent with

- **unif(c)**: a_n uniform on {0, …, ⌊cn⌋};
- **geom(c)**: a_n geometric on {0, 1, …} with mean cn;
- **pow(α)**: a_n uniform on {0, …, ⌊n^α⌋};
- **gapc**: a_n = 1 + geometric with mean (log n)/2, a Cramér-type model of halved gaps.

Adding a_n updates the right diagonal of the triangle (D′₀ = a_n, D′_{k+1} = |D_k − D′_k|), and the
new last entry is the left-diagonal entry b_n. A **failure** at n is b_n ≥ 2. Per dyadic bin
[2ᵏ, 2ᵏ⁺¹) the program records the share of failing n, failure **episodes** (maximal runs of
consecutive failures), the number of seeds with any failure, and PR 154's **dominance** event
(a_n larger than the sum of the old right diagonal). The program agrees with a brute-force full
triangle in Python on two test cases (unif 0.5 and unif 4, N = 300: 0 and 19 failures each).

Runs: N = 32,768 with 200 seeds for two independent grids (seed bases 1 and 3), N = 65,536
with 100 seeds near the thresholds (seed base 2), and N = 131,072 with 200 seeds for two points.

## Results

### The per-bin burst probability

Failures come in bursts: a seed that fails once usually fails many times in the same stretch, so
counting failing n overstates how often something happens. The robust quantity is p_k(c), the
share of seeds with at least one failure in the dyadic bin [2ᵏ, 2ᵏ⁺¹). If p_k(c) stays bounded
away from 0 as k grows, bursts keep arriving in every bin and failures recur forever (the bins are
long and only weakly dependent). If p_k(c) → 0 fast enough, the model is eventually Gilbreath.

Second grid (N = 32,768, 200 seeds, seed base 3), seeds failing per bin, k = 8 … 14:

| model | 256 | 512 | 1k | 2k | 4k | 8k | 16k |
| --- | --- | --- | --- | --- | --- | --- | --- |
| unif 0.25 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| unif 0.5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| unif 1 | 2 | 0 | 1 | 0 | 0 | 0 | 0 |
| unif 2 | 12 | 19 | 9 | 9 | 13 | 5 | 9 |
| unif 4 | 54 | 36 | 33 | 31 | 35 | 36 | 38 |
| geom 0.25 | 39 | 41 | 24 | 40 | 30 | 25 | 30 |
| geom 0.5 | 85 | 70 | 60 | 56 | 61 | 52 | 67 |
| geom 1 | 121 | 113 | 88 | 89 | 87 | 60 | 73 |
| geom 2 | 142 | 138 | 121 | 123 | 115 | 94 | 93 |
| geom 4 | 168 | 169 | 154 | 159 | 131 | 125 | 124 |
| pow 1.1 | 12 | 13 | 12 | 18 | 15 | 22 | 25 |

Near the thresholds (N = 65,536, 100 seeds, seed base 2), k = 8 … 15:

| model | 256 | 512 | 1k | 2k | 4k | 8k | 16k | 32k | last failure |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| geom 0.06 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 0 | 4,224 |
| geom 0.08 | 0 | 2 | 1 | 1 | 0 | 0 | 0 | 2 | 60,616 |
| geom 0.10 | 2 | 3 | 2 | 1 | 3 | 1 | 1 | 2 | 58,992 |
| geom 0.15 | 3 | 6 | 7 | 5 | 9 | 5 | 4 | 5 | 65,536 |
| unif 0.6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 40 |
| unif 0.75 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 31 |
| unif 0.9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 43 |
| unif 1.0 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1,137 |
| unif 1.25 | 3 | 1 | 0 | 0 | 1 | 0 | 1 | 0 | 19,601 |
| unif 1.5 | 1 | 4 | 3 | 2 | 3 | 2 | 4 | 2 | 44,740 |

What the tables show:

- **Above a threshold, p_k(c) is roughly flat in k.** For unif 2 and 4, geom ≥ 0.1 and pow 1.1 the
  share of failing seeds per bin does not decay over seven to eight doublings (geom 1–4 drift down
  slowly, pow 1.1 drifts up). Within a failing bin the share of failing n decays like n^(−θ) with
  θ ≈ 0.3–0.5, so the total number of failures up to N grows like a power of N.
- **Below it, failures stop early.** unif(c) for c ≤ 0.9 has no failure after n = 43 in 100 seeds
  up to 65,536 (and unif 0.1 none at all up to 131,072). pow(α) for α ≤ 0.9 stops by n = 92, and the
  Cramér-type gapc model by n = 25.
- **Uniform gaps: transition between c ≈ 1 and 1.5.** unif 1 has a few bursts before n ≈ 1,100 and
  then none (in both grids, 300 seeds in total); unif 1.25 has sparse bursts up to 19,601; unif 1.5
  has bursts in every bin. Since unif(c) has mean cn/2, this is a mean gap of about 0.5–0.75 n.
- **Geometric gaps fail at much smaller c.** Bursts appear in every bin already at c = 0.1, and
  sporadically at 0.06–0.08. At N = 131,072 with 200 seeds, geom 0.1 still fails at n = 95,548. With
  only a few failing seeds per bin, whether p_k(c) stays positive for every c > 0 (rare failures
  forever) or vanishes below some c* cannot be decided from these runs.

### Dominance is not the mechanism

PR 154's mechanism (a_n beats the whole old right diagonal) accounts for 0.1–1.5% of failures in
every geometric run, under 1% for unif 2 and 4, and at most 10% of the handful of late failures in
unif 1. Failures in dense models come from somewhere else.

## Reading

- For natural dense models, failure does start at linear growth. Uniform gaps on {0, …, ⌊cn⌋} show
  no late failures for c ≤ 0.9 and recurring bursts from c ≈ 1.5; geometric gaps with mean cn
  recur from c ≈ 0.1. Sublinear growth shows none. This matches the shape of Chase–Hunter–Tao
  Theorem 1.3 (independent gaps of size at most δn behave) and locates where natural models
  actually stop behaving.
- The mechanism is not dominance, so PR 154's proof idea does not transfer. A proof of failure for
  unif(2), say, needs a different argument.
- Tails matter as much as the growth rate: geometric gaps, with exponential tails, fail at about a
  tenth of the c where uniform gaps do (compared by mean gap: 0.1n against about 0.6n).

## Limits

- Finite N: every "no failure" statement is up to the N stated. Bursts are rare near the threshold,
  so 100–200 seeds cannot pin c* precisely.
- Clustered failures make error bars from Poisson counts too small.
- Some runs overlapped by mistake (an older build of the same program with the same seeds), which only
  cost time; every output was checked for its header and completeness. The first grid's unif 0.25
  file was truncated; the second grid covers that point.

## Reproduce

    gcc -O3 -march=native -fopenmp scripts/phase-d/dense.c -o dense -lm
    ./dense geom 0.1 65536 100 2 > geom_0.1.txt
    python3 scripts/phase-d/fit.py geom_0.1.txt
