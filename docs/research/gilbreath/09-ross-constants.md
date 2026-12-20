# Ross’s Gilbreath depth constants: research notes for Phase C

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/GjiEx2nmtKYPZLgF5ZCDca). See the [index](README.md) for status and caveats.

Michael M. Ross computed c₄, c₅ and c₆ exactly in July 2026, and an independent recomputation here confirms all three. Nobody has published c₇ or later, and the 1/i decay is still untested beyond Monte Carlo.

## Values

cᵢ is the expected entry at depth i of the Gilbreath array built from iid Exp(1) inputs. Ross’s c₄, c₅ and c₆ all match my own independent exact computation digit for digit.

| i | cᵢ exact | decimal | binary digit sum | computed by |
| --- | --- | --- | --- | --- |
| 0 | 1 | 1 | 0 | trivial |
| 1 | 1 | 1 | 1 | Chase–Hunter–Tao |
| 2 | 7/9 | 0.777778 | 1 | Chase–Hunter–Tao |
| 3 | 227/288 | 0.788194 | 2 | Chase–Hunter–Tao |
| 4 | 778959731701 / 1447295850000 | 0.538217 | 1 | Ross; confirmed here |
| 5 | 14008668886481596262550223816901 / 25320304994525128311856832700000 | 0.553258 | 2 | Ross; confirmed here |
| 6 | 153-digit numerator / 154-digit denominator | 0.448389 | 2 | Ross; confirmed here |

The full c₆ fraction is in Ross’s `data/exact_values.json`. Its denominator’s largest prime factor is 331, against 17 for c₄ and 47 for c₅. The fractions are in lowest terms, and they are OEIS [A397880](https://oeis.org/A397880) (numerators) and [A395556](https://oeis.org/A395556) (denominators).

The sequence is not monotone (c₂ < c₃, c₄ < c₅). Ross ties the bumps to the binary digit sum of i.

## Method

Ross uses a sign-cone decomposition: brute force over every sign pattern, with exact integration of each piece. The apex of a depth-i pyramid on inputs a ∈ ℝⁱ⁺¹ is piecewise linear, so fixing the sign of every one of the i(i+1)/2 subtractions gives a polyhedral cone on which the apex is a single integer linear form l.

1. Enumerate all 2^(i(i+1)/2) sign patterns.
2. For each, get the cone’s extreme rays exactly with cddlib in GMP rational mode.
3. Split non-simplicial cones into simplicial ones. Ross uses a floating-point Delaunay triangulation, then recomputes every determinant exactly.
4. Integrate against the density e^(−a₁−…−aₙ) in closed form over each simplicial cone with rays vₖ, using cₖ = 1·vₖ:

```latex
\int_C e^{-\mathbf 1\cdot a}\,da = \frac{|\det V|}{\prod_k c_k}, \qquad \int_C (l\cdot a)\,e^{-\mathbf 1\cdot a}\,da = \frac{|\det V|}{\prod_k c_k}\sum_k \frac{l\cdot v_k}{c_k}
```

The built-in certificate is that the masses of all cones sum to exactly 1. The pipeline also reproduces 7/9 and 227/288, and Monte Carlo with 2–5.5 × 10⁸ samples agrees within about 1.6 standard errors.

My check used my own code with an exact recursive “cone over facets” triangulation, so it shares only cddlib with Ross and uses no floating point. It reproduced c₁ through c₆ with total mass exactly 1; c₆ took 22 minutes on 3 cores. It also found that every sign pattern through depth 6 gives a full-dimensional cone, all 2,097,152 of them at depth 6. Ross’s data file calls 26,912 a lower bound from Monte Carlo and says infeasible cones start at depth 5; the exhaustive count shows none do. Random samples at depths 7 and 8 were also 100% full-dimensional, so every sign pattern may be realizable. That would be a small lemma worth proving.

## Prior work on c₇ and the 1/i decay

No exact value past c₆ is published anywhere I could find: not in the OEIS entries (last edited 18 Dec 2026, still n = 0..6), Tao’s blog thread, Ross’s repo, or arXiv. arXiv:2607.08712 is still at v1, so the values Tao promised to add in a revision have not appeared.

The 1/i guess comes from Chase–Hunter–Tao’s Remark 1.5. They prove Σᵢ≤ₙ cᵢ ≥ log(n + e), so cᵢ cannot decay faster than about 1/i on average, and they “tentatively conjecture” that 1/i is the true rate without rigorous support. They also cannot prove cᵢ → 0 or even that cᵢ is bounded.

Ross’s only test is Monte Carlo to depth 8192 (48 batches of width-8192 rows, plus 96 batches at width 4096). He proposes cᵢ ≈ C·λ^(s₂(i))/i, with s₂ the binary digit sum and an effective λ that drifts between 1.14 and 1.20. He says the 1/i shape only appears inside a fixed digit-sum class.

His own shipped data does not support a flat 1/i, even inside the simplest class. Along powers of two (s₂ = 1), i·cᵢ keeps climbing:

| i | 16 | 64 | 256 | 1024 | 4096 |
| --- | --- | --- | --- | --- | --- |
| i·cᵢ | 2.60 | 3.14 | 3.44 | 3.88 | 4.5 ± 0.3 |

A weighted fit over i = 16 to 4096 gives i·cᵢ ≈ 1.68 + 0.231·log₂ i (± 0.003), and a constant fits with χ² = 4833 on 8 degrees of freedom. So at reachable depths the data look more like cᵢ ≈ (a + b log i)/i than C/i. That could be a slow transient or a real log factor; both stay consistent with the proven lower bound. This is my reading of his data, not a claim in his note.

## Feasibility of c₇ and c₈

c₇ is within reach with the current method on a modest cluster, but c₈ needs a new idea. I timed my exact Python code on random sign patterns at each depth on this 4-core machine:

| depth | sign patterns | rays per cone | simplices per cone | ms per cone | total, Python |
| --- | --- | --- | --- | --- | --- |
| 5 | 32,768 | 6.9 | 2.0 | 0.9 | 8 s on 4 cores |
| 6 | 2.1 million | 8.8 | 3.6 | 1.8 | about 1 core-hour |
| 7 | 268 million | 11.5 | 9.7 | 4.3 | about 320 core-hours |
| 8 | 69 billion | 14.5 | 21 | 10.5 | about 200,000 core-hours |

The work grows by a factor of about 2^(i+1) per depth, from the pattern count, times a factor of 2–3 from bigger cones.

- **c₇:** about 320 core-hours as written, or 160 using mirror symmetry, since reversing the inputs maps cones to cones with equal contributions. A compiled version would likely be 10–50× faster (my estimate, not measured), so a few days on one machine or hours on a cluster.
- **Exact summation is a second cost.** c₆’s denominator already has 154 digits, and c₇’s will be far longer. Adding 268 million fractions one by one with gcds will dominate unless contributions are grouped by denominator, or summed into a fixed common denominator built from the possible products of ray weights 1·v.
- **c₈:** even a 50× speedup leaves about 4,000 core-hours. It needs an algorithmic cut, not tuning.

Candidate cuts, none tried yet:

1. Use E|X−Y| = EX + EY − 2E min(X,Y) on the two depth-(i−1) sub-pyramids, so cᵢ = 2cᵢ₋₁ − 2E min(L, R). That drops the apex sign, a 2× saving.
2. A transfer recursion along the right diagonal. Adding input aₙ₊₁ maps the old diagonal d to a new one d′ with d′₀ = aₙ₊₁ and d′ₖ₊₁ = |dₖ − d′ₖ|, with unit Jacobian, and cₙ₊₁ is the mean of the last coordinate. Carrying the diagonal’s density as piecewise exponential terms could merge pieces that brute force keeps apart. That is the most promising route past c₇, but its gain is unknown.
3. Integrate the top row’s coordinates out analytically before splitting into cones.

## What this means for Phase C

The Python prototype step in the [Lean plan](02-lean-plan.md) is effectively done: Ross’s method works, and my independent version reproduces c₁–c₆. The original contribution left in Phase C is c₇, a Lean-checked c₄, and a sharper test of the decay.

- **Correct the plan’s “most cells empty” assumption.** Through depth 6 no sign pattern is empty, and samples at depths 7 and 8 found none either. Pruning will not save work. The count is the full 2^(i(i+1)/2).
- **Lean scope.** c₂, c₃ and c₄ (64 and 1,024 cones) are realistic to evaluate in Lean with `Rat`. c₅ (32,768 cones) is borderline. c₆ and later should be computed outside Lean and only certified, if at all.
- **Possible lemma:** every sign pattern is realizable, so all 2^(i(i+1)/2) cones are full-dimensional. It is small, true in every case checked, and seems unpublished.
- **New result within reach:** c₇ for about 160 core-hours of Python, or much less compiled. It would be the first new exact value since July 2026, and it is OEIS-ready.
- **Decay test:** c₇ alone will not settle 1/i. A cleaner test is a larger Monte Carlo along powers of two and along 2^k − 1, to separate a log factor from a transient in i·cᵢ.

## Sources

- Z. Chase, Z. Hunter, T. Tao, [Gilbreath’s conjecture: a Cramér random model and a deterministic analysis](https://arxiv.org/abs/2607.08712), arXiv:2607.08712 v1 (9 Jul 2026), §1.3 and Remark 1.5.
- M. M. Ross, [Empirical Structure of the Gilbreath Decay Constants](https://zenodo.org/records/21326026), Zenodo (12 Jul 2026). I read the record page; this session’s network blocks Zenodo, so I worked from the repo instead.
- M. M. Ross, [michaelmross/Gilbreath](https://github.com/michaelmross/Gilbreath) (last commit 17 Aug 2026): `src/exact_ci.py`, `data/exact_values.json`, and the Monte Carlo batches in `data/`.
- OEIS [A397880](https://oeis.org/A397880) and [A395556](https://oeis.org/A395556).
- T. Tao, [blog post and comments](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/) (11–29 Jul 2026).
- My verification and timing scripts: [`workloads/gilbreath/constants/`](../../../workloads/gilbreath/constants/).
