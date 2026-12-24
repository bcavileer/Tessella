# The probability layer

Written 24 December 2026. The deterministic side of Phase A is finished (note 20: every form of
Theorem 1.6 now has a sharp counterpart), so the probability layer is the main track. This note
records what it needs, what is built, and what is next.

Earlier notes 19 and 20 called this layer "out of scope". Those lines are stale; see the README's
Phase A item.

## What Theorem 1.2 is

Three different papers in the reading list have a "Theorem 1.2", so pin it down first. The one
meant here is **Chase, Hunter and Tao, arXiv 2607.08712, Theorem 1.2**: Gilbreath's property holds
almost surely in the Cramér model, where the entries are independent geometric variables with
parameter `p_n = 2 / (2 + log n)`. Arzeno formalizes it as `teorema_1_2_cramer`. Note that CHT's
*general* random-model theorem is 1.3, not 1.2, and that arXiv 2612.17568's Theorem 1.2 is a
different statement about Banks's version of Granville's model. Note 08's mapping table is what
settles the correspondence.

## The chain

| Step | Status |
| --- | --- |
| Deterministic input: a failure pins every entry | **Done** — `pinned_of_large_bottom` (note 19), no tower in the statement |
| Tower count, binomial form | **Done** — `card_towers_le` (note 19) |
| Tower count, real form `2^D · (e·n/D + e)^(2D)` | **Done 24 Dec** — `card_towers_le_real` (note 19) |
| Escape bound for one entry | **Done 24 Dec** — `sum_geomPmf_le_of_separated` (finite) and `tsum_geomPmf_le_of_separated` (any separated set), below |
| Proposition 4.1, the failure bound | Not started |
| Theorem 1.3, general random models | Not started |
| Theorem 1.2, Cramér model | Not started |

## The escape bound (done)

`proofs/Tessella/Proofs/Core/GilbreathEscape.lean`, a new module, audited by
`check_headline_axioms` (now 16 research modules).

`pinned_of_large_bottom` says a failure forces every entry into a set of admissible values with no
two consecutive integers. `Separated` names that shape, `geomPmf p k = p · (1 - p)^k` is the
Cramér model's weight on one entry, and

```
sum_geomPmf_le_of_separated : 0 < p → p ≤ 1 → Separated S → ∑ k ∈ S, geomPmf p k ≤ 1 / (2 - p)
```

is the estimate. The proof pairs each `k ∈ S` with `k + 1`: separation makes the pairs disjoint,
so the paired weights still sum to at most the whole geometric mass 1, and the weight of `k + 1`
is `(1 - p)` times that of `k`, so the paired sum is exactly `(2 - p)` times the sum over `S`.

`Separated` is stated on `Set ℕ`, not `Finset ℕ`, because the admissible values of a pinned entry
have no reason to be finite. `tsum_geomPmf_le_of_separated` is the form that matters:

```
tsum_geomPmf_le_of_separated : 0 < p → p ≤ 1 → Separated S → ∑' k : S, geomPmf p k ≤ 1 / (2 - p)
```

for any `S : Set ℕ`. Separation passes to subsets (`Separated.subset`), so every finite part of `S`
is capped by the finite bound, and the sum is the supremum of those partial sums
(`Summable.tsum_le_of_sum_le`).

Two corollaries fix the shape CHT's hypothesis wants: `escape_lt_one` (the bound is below 1 once
`p < 1`, so `ε = (1 - p) / (2 - p)` is positive) and `escape_le_half_mul`
(`1 / (2 - p) ≤ (1 + p) / 2`, so the bound tends to `1 / 2` as `p → 0`).

The bound is sharp: at `p = 1` the variable is 0 almost surely and `S = {0}` attains 1.

**Why `1 / 2` is the number that matters.** The Cramér parameter `p_n → 0`, so the escape
probability per entry tends to `1 / 2` and the chance that all `n` entries escape is about `2^(-n)`.
That is what has to beat the tower count `2^D · (e·n/D + e)^(2D)` of `card_towers_le_real`, which it
does once `D = o(n / log n)`. The two halves of the argument are now both in Lean; what is missing
is the step that multiplies them.

## What is next, and the obstruction in it

**Proposition 4.1.** The bound is `2^D · (e·n/D + e)^(2D) × √(∏ ρ_i)` under a conditional escape
hypothesis. Both factors now exist separately. Joining them needs the per-entry bound applied
*conditionally on the other entries*, and that is where the real work is:

- `pinned_of_large_bottom` pins entry `m` by a set determined by the entries on **one side** of
  `m`, but which side depends on the configuration. Sequential conditioning works when the side is
  consistent, so the argument takes the indices pinned from one side — at least half of them. That
  is where the **square root** in Proposition 4.1 comes from, and why the tower count is needed
  at all despite `pinned_of_large_bottom` carrying no tower.
- So the Lean statement needs a conditional probability bound over a product measure
  (`MeasureTheory.Measure.pi`), not just the sum estimate above. This is the first part of the
  Gilbreath work to need measure theory; everything before it is combinatorics over `ℕ`.
- The concrete next step, before the side-consistency problem is even met: turn `geomPmf` into a
  measure on `ℕ` and restate the escape bound for it. That means a `PMF` from `geomPmf` — the
  mass-1 fact is `tsum_geomPmf`, but it has to cross from `ℝ` to `ℝ≥0∞` — and then
  `PMF.toMeasure`, giving `geomMeasure p S ≤ ENNReal.ofReal (1 / (2 - p))` for separated `S`.
  Only after that does `Measure.pi` and the one-coordinate conditional bound make sense. The
  `ℝ`-valued bounds above are deliberately stated first because they are where the mathematics
  is; the `ENNReal` crossing is bookkeeping, but it is not short.
- Arzeno's `δ` in Theorem 1.3 is existential, not explicit (note 08). A faithful port inherits
  that, so a first version should not promise an explicit constant.
