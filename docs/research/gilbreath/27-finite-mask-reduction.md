# Note 27 — The finite-mask reduction (Yi Yu)

**Status:** read from the source, not from a summary. This is the one result in the late-2026
reference set that states something the corpus did not have, and it bears directly on the
`{0, d}` condition [note 24](24-mod-four-census.md) identified as the binding half. Its
hypothesis is unproved and the conjecture stays open.

## The source

*The Gilbreath Conjecture (Wikipedia/Gilbreath.lean): Finite-Mask Recurrence and Conditional
Bound Transfer*, Yi Yu (New York University), Zenodo record
[24700471](https://zenodo.org/records/24700471), published 30 November 2026, version v1,
preprint.

Both files were fetched and the digests match the record page: the PDF
`ext_wikipedia_gilbreath_gilbreath_conjecture_sc.pdf`, md5
`93d5f61dee79c10d6646ad537c0df56a`, and the LaTeX source
`ext_wikipedia_gilbreath_gilbreath_conjecture_sc.tex`, md5
`f975ded9aad6fcff714672c4548eae85`. **The statements and proof below are read off the `.tex`,
not reconstructed from the abstract.**

The record's own provenance field, verbatim: *"written proof, AI-reviewed, not formalized in
Lean; no human peer review"*, produced by AI models *"in an automated pipeline"* with the
author directing it and taking responsibility. The title's "Gilbreath.lean" is a pipeline
label, not a formalization — the record says plainly there is none. Treat it as the same
category as Eto (note 25): disclosed, reproducible from the source it ships, unrefereed.

## What is proved

Notation is the paper's. `d^0(j) = p_j`, the primes themselves, and
`d^{k+1}(j) = |d^k(j+1) − d^k(j)|`, so Gilbreath's conjecture is `d^k(0) = 1` for all `k ≥ 1`.
For `k, j ≥ 1` the interior entries are even, and `b_k(j) = d^k(j)/2 mod 2` is the halved entry
mod 2 — our half-gap parity triangle, shifted by the row convention, and the same object as
`halfGap_parity` in
[`GilbreathModFour.lean`](../../../proofs/Tessella/Proofs/Core/GilbreathModFour.lean).

**Part 1 (finite-mask recurrence).** For every `j ≥ 1` and every nonzero mask
`(a_0, …, a_r) ∈ F_2^{r+1}`, the sequence `∑_i a_i b_k(j + i)`, `k ≥ 1`, takes both values
infinitely often. In particular no fixed interior column is eventually periodic mod 4.

**Part 2 (conditional bound transfer).** If `M = limsup_k d^k(j) < ∞` for some `j ≥ 1`, then
`limsup_k d^k(i) ≤ M` for every `1 ≤ i ≤ j`, and `limsup_k d^k(0) ≤ M − 1`. In particular **an
eventual `{0, 2}` bound in any one fixed interior column gives `d^k(0) = 1` for all large `k`,
with no bound assumed in the intervening columns.**

## How

Part 1 has two halves.

*Aperiodicity of the prime residues mod 4, in prime order.* If `χ(p)` were eventually periodic
with period mean `μ`, the partial sums of `χ(p) − μ` would be bounded, and summation by parts
would make `R(s) = ∑_{p>2} (χ(p) − μ) p^{−s}` holomorphic on `Re s > 0`. Taking logarithms of
the Euler product for `s > 1`,

```
log L(s,χ) = μ ∑_{p>2} p^{−s} + R(s) + ½ ∑_{p>2} p^{−2s} + ∑_{p>2} ∑_{ℓ≥3} χ(p)^ℓ / (ℓ p^{ℓs}).
```

As `s ↓ 1` every term but the first stays bounded, and the divergence of `∑ 1/p` forces
`μ = 0`. The identity then extends to real `s > 1/2`, where `L(s,χ) > 0`; as `s ↓ 1/2` the
square term diverges while `log L(s,χ)`, `R(s)` and the triple sum (bounded by a constant times
`∑ p^{−3/2}`) do not. Contradiction. This is elementary — positivity of `L(s,χ)` on the reals
and `∑ 1/p = ∞`, nothing deeper.

*Linear algebra over `F_2`.* With `S` the shift `(Sb)(j) = b(j+1)` and `D = 1 + S`, halving the
interior rule and reducing mod 2 gives `b_{k+1} = D b_k`, so `b_k = D^{k−1} b_1` — taking an
absolute value does not change a residue mod 2. For a mask polynomial `A(z)`, if
`c_k = (A(S) b_k)(j)` were constant from `K` on, then `D + 1 = S` gives
`(D^t q(S) b_1)(j) = 0` for every `t ≥ 0`, with `q(z) = z(1 + z)^{K−1} A(z)`. In `(D^t u)(j)`
the coefficient of `u(j + t)` is 1 and every other index lies in `[j, j + t)`, so induction from
`u(j) = 0` gives `u ≡ 0` on the tail. Since `q ≠ 0` and its leading coefficient is 1, this is a
forward recurrence of order `deg q`: finitely many states, so `b_1` is eventually periodic. But
`p_{n+1} − p_n ≡ 2 b_1(n) (mod 4)`, and summing over two periods would give
`p_{n+2P} ≡ p_n (mod 4)` for large `n`, against the aperiodicity just proved.

Part 2 is four lines and uses only the **single-bit case** of part 1. Let `y_k` be an interior
column eventually bounded by `M` and `x_k` its left neighbour, so `x_{k+1} = |x_k − y_k|`. Once
`y_k ≤ M`, the interval `[0, M]` is invariant for `x_k`. If `x_k` never entered it, every step
would be `x_{k+1} = x_k − y_k`; part 1 makes `y_k > 0` infinitely often, so the nonnegative
decrements sum to infinity, contradicting `x_k > M`. Iterate leftward; at column 0 the entries
are odd, which improves `M` to `M − 1`. With `M = 2` the only eventual value at column 0 is 1.

## Why it matters here

[Note 24](24-mod-four-census.md) closed with the `{0, d}` half of the band condition being the
binding one, because a `{0, d}` stretch with `d` even leaves no parity trace. **Part 2 is a
reduction whose hypothesis is exactly that condition at `d = 2`**, and it reaches the head
without controlling anything in between. That is a different shape from everything in this
corpus:

* ours is **row-wise** — the band of depth `W` over the first `S` half-gaps, finite at each
  height, which is what `gilbreath_of_bands` and the whole criterion family consume;
* this is **column-wise** — one column, all the way down, in the limit.

Neither implies the other. His is an eventual statement with no bound on where "eventually"
begins, so it cannot certify a height the way note 12's certificate does; ours is finite but
needs the whole band rather than one column.

**It does not conflict with [note 26](26-linear-functionals.md).** Part 1 lives entirely inside
the `F_2[S]`-module picture — `D = 1 + S` is our parity step — and note 26 closes off linear
*invariants* of the triangle, not theorems *about* the parity triangle. A mask is a linear
functional of a window, and part 1 says the one thing the probe in note 26 could not ask: not
that some mask is self-determining, but that no mask is eventually constant. Those are
compatible, and together they say the linear world is informative about the primes while
supplying no new conserved quantity.

## What it does not give

* **The hypothesis is unproved.** No interior column is known to have finite limsup, and that
  is the whole content of "conditional". Nothing in the paper argues it is easier than
  Gilbreath; the paper says "the full conjecture remains open".
* **No effectivity.** "Eventually" is not quantified anywhere, so the reduction says nothing
  about any finite height.
* **No formalization.** The record states this outright. Part 1's two halves are the piece a
  Lean project could take on: the `F_2[S]` argument is short and close to machinery already
  here, and the aperiodicity half needs `L(s,χ)` positivity on the reals plus `∑ 1/p = ∞`,
  both of which Mathlib has.
* **Priority is not established.** The paper's own related-work section says it found no earlier
  statement of either assertion but "cannot rule out an earlier statement or a stronger
  Gilbreath-array result implying either". It cites Shiu (2000), Lemke Oliver–Soundararajan
  and Odlyzko (1993) — all three already in this corpus — and notes that Shiu's strings result
  is *stronger* than the residue aperiodicity it uses.

## Next, if this thread is taken up

Formalize the single-bit case of part 1: for every `j ≥ 1`, `b_k(j) = 1` for infinitely many
`k`. It is the only part of part 1 that part 2 consumes, it is the smaller of the two halves,
and it would make the reduction's engine checkable without the full mask statement. The
`F_2[S]` step would sit naturally beside `halfGap_parity` and `val_pow_two_mod_two`.
