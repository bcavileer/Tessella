# Faster exact algorithm for Gilbreath constants

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/Wc66HJ9zr1hVcdvGx5KDr9). See the [index](README.md) for status and caveats.

A compiled rewrite of the sign-cone method makes exact c₈ feasible at about 430 core-hours, down from about 200,000. It has already produced exact c₇ ≈ 0.491265850785812 in 0.64 core-hours. The speedup comes from engineering, not new mathematics. Every one of the 2^(n(n+1)/2) sign cones is still visited, but each costs microseconds instead of milliseconds, and neighbouring cones share their work. I found no symmetry or recursion that skips cones, apart from mirror symmetry (×2). c₉ stays out of reach.

| Constant | Before (Python + cddlib) | Now (C, exact) |
| --- | --- | --- |
| c₆ | \~1.4 core-hours | 7.6 core-seconds |
| c₇ | 160–320 core-hours (estimate) | 0.64 core-hours (done) |
| c₈ | \~200,000 core-hours (estimate) | \~430 core-hours (estimate, 350–550) |

## Method

The new program still integrates over every sign cone, but it does the geometry about 1,000 times faster per cone. It uses four ideas.

1. **Depth-first incremental double description.** The sign constraints are added one node at a time, level by level. Each cone is split by the next hyperplane into its + and − children, and the new extreme rays come from adjacent pairs of rays on opposite sides. Adjacency is tested combinatorially with 64-bit incidence masks, so no LP and no cddlib call is needed. Each split serves both children, and every prefix of signs is computed once and shared by all of its descendants.
2. **Rank-free triangulation.** Facets of a face are found as the maximal sets among the face’s tight-ray sets, using bit operations only. The old code ran an exact rank test for every candidate facet.
3. **Stokes reduction to the input facets.** The apex is unchanged by adding the same constant to every input, and so is every node constraint. Applying the divergence theorem along the all-ones direction gives the identity below. Only the facets where an input is zero need triangulating, and they are one dimension lower.
4. **Reflection symmetry.** Reversing the inputs maps a sign pattern to its mirror image with the same integral. The search keeps one level-1 pattern from each mirror pair and doubles it, which halves the work (×1.78 at depth 6, close to ×2 at depth 8).

```latex
\int_C L(x)\,e^{-\sum x}\,dx \;=\; \frac{1}{n+1}\sum_{j:\ \{x_j=0\}\text{ is a facet of }C} \int_{C\cap\{x_j=0\}} L(x)\,e^{-\sum x}\,d\sigma
```

**Exact arithmetic.** Determinants are exact with fraction-free elimination in 128-bit integers, with an overflow check. Each simplex adds an exact rational term with GMP. Terms are summed through a binary tree, so the large late additions are rare. The total exponential mass must come out exactly 1, and that serves as the correctness certificate, as before.

Code: [`scripts/constants/fast/gil.c`](scripts/constants/fast/gil.c). Build with `gcc -O2 -march=native -DEXACT gil.c -lgmp`, then run `SYM=1 ./gil 6`.

## Validation

The program reproduces every known exact value, and the exponential mass comes out exactly 1 at each depth. Timings are on one core of this container.

| Depth | Result | Cones | Time, exact (one core) | Earlier Python time |
| --- | --- | --- | --- | --- |
| 2 | 7/9 | 8 | <0.01 s |  |
| 3 | 227/288 | 64 | <0.01 s |  |
| 4 | 778959731701/1447295850000 (Ross) | 1,024 | <0.01 s |  |
| 5 | matches d5.txt digit for digit | 32,768 | 0.09 s |  |
| 6 | matches d6.txt digit for digit (154-digit denominator) | 2,097,152 (1,179,648 with symmetry) | 7.6 s | 1,303 s on 4 workers |

A floating-point build (no GMP) gives the same values to 15 digits about twice as fast. It is useful for quick checks of a new idea.

## Cost of c₇ and c₈

c₇ is done, and c₈ should take about 450 core-hours. That is roughly 1/450 of the earlier estimate of 200,000.

**c₇, measured on a full run.** The exact run took 2,301 CPU-seconds (0.64 core-hours), as four tasks of 33.5 million cones each, about 10 minutes of wall time on this container. The exponential mass is exactly 1. The result has a 473-digit numerator and a 474-digit denominator, whose largest prime factor is 1327.

```latex
c_7 \approx 0.491265850785812
```

A fresh Monte Carlo run with 2×10⁸ samples gives 0.491293 ± 0.000051, which is 0.53 standard errors from the exact value. The full fraction is in [`scripts/constants/fast/c7.txt`](scripts/constants/fast/c7.txt).

**c₈, estimated from samples.** I timed 64 random 4,096-cone subtrees at depth 8 (about a million cones in total).

| Quantity | c₇ (measured) | c₈ (sampled) |
| --- | --- | --- |
| Sign cones | 2.7×10⁸ | 6.9×10¹⁰ |
| Cones visited with symmetry | 1.34×10⁸ | about 3.6×10¹⁰ |
| Simplices per cone | 7.7 | 12–14 |
| Exact time per cone | 17 µs | 43 µs |
| Floating-point time per cone | 6.4 µs | 15.5 µs |
| Total, exact | 0.64 core-hours | about 430 core-hours (likely range 350–550) |
| Earlier Python estimate | 160–320 core-hours | 200,000 core-hours |

The c₈ search splits into independent subtrees by sign prefix, with no shared memory. On a 64-core machine it is about 7 hours of wall time. At spot prices of around 1–2 cents per core-hour, that is roughly $5–10.

**One fix is needed first.** At depth 8, ray sums reach about 6,000. Rarely, the 128-bit fraction-free determinant could overflow. The code detects this and stops, and none of the 2 million sampled cones hit it. A GMP fallback for that case is a few lines of code.

## Why no recursion beats enumerating every cone

I found no transfer or recursive structure that avoids visiting each of the 2^(n(n+1)/2) sign cones. Every sign pattern is full-dimensional (checked by sampling at depths 4 to 8), so the apex really has that many linear pieces. The approaches I tried all come back to the same count:

- **Row densities, level by level.** Each new row is a function of the row above, so its density is a pushforward that drops one dimension per level. But the breakpoints of the level-1 density already form an arrangement of about 500 hyperplanes in 8 dimensions at depth 8. Nothing merges.
- **Diagonal Markov chain.** Adding one input updates the right-hand diagonal of the triangle from the old diagonal alone. The map is unimodular on each sign cone, so the state density is again a sum over all sign patterns.
- **Integrating the last input in closed form.** As a function of the last input, the apex is a zigzag with slopes ±1, so its 1-D integral is closed-form. The ordering of the breakpoints still splits the other inputs into the same cones.
- **Minimum conditioning** (Liu’s identity; the same as the Stokes step above) removes one dimension but not the pattern count. It gives about 20% on simplex work, which is how it is used here.
- **Conditioning on the full order of the inputs** (independent exponential spacings) fixes the level-1 signs and many level-2 signs. But 9! orders cost more than the 2^8 level-1 patterns they replace.
- **Rational generating function.** The moment generating function is rational with positive rational poles. Fitting it would need exact moments, which are as hard as cₙ itself.

So the gain comes from doing each cone in microseconds and sharing work between neighbouring cones, not from skipping cones.

## Literature and next steps

No one has published a method beyond sign-cone enumeration. Exact values stop at c₆ ([Ross repository](https://github.com/michaelmross/Gilbreath), [Ross note](https://zenodo.org/records/21326026)). Liu’s papers prove that the moment generating function is rational and give the minimum-conditioning identity. They compute the tail constant Kₙ only up to depth 6 ([Liu, minimum conditioning](https://zenodo.org/records/21744798), [Liu, rational transforms](https://zenodo.org/records/23700430)). Tao’s applet uses Monte Carlo ([Tao, making-of page](https://teorth.github.io/tao-web/apps/gilbreath-cn-making-of.html)). The general tools for exact integration over polytopes (LattE integrale, [De Loera et al.](https://arxiv.org/pdf/1108.0117)) work one polytope at a time, so they would not share work between neighbouring cones the way this search does.

Further speedups I didn’t build, each worth roughly 1.5–3×:

- Cheaper exact sums: per-subtree sums modulo a few primes, or buckets keyed by denominator, in place of a GMP rational per simplex. Exact arithmetic is about 60% of the current time.
- Reusing facet triangulations between the two children of the last split, which share the facet on the splitting hyperplane.
- Choosing the node order to keep ray counts small.

Depth 9 (c₉) has 2^45 cones, 512 times as many as c₈. It is out of reach with this method, at roughly 10⁵ core-hours or more.
