# Phase D after truth-mines PR 154

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/2Dbe5oCX9b1fomCScMQRah). See the [index](README.md) for status and caveats.

## Bottom line

Yes, PR 154 covers Remark 4.5, and goes well past it. It proves in Lean that the growth hypothesis in Chase–Hunter–Tao Theorem 1.3 cannot be relaxed to gaps of about n/2: there is an independent model with every a\_n ≤ n/2 + 2√n + 3, uniform 2-separated anti-concentration for any ε < 1/2, and Gilbreath failure infinitely often, almost surely. So the failure side drops from 2^(n+1) to linear. The gap is now δ(ε)·n versus n/2, a constant factor, not exponential. Phase D as written (formalize the 2^(n+1) piece count, then try to lower it) is superseded.

## What the PR proves

- **Where:** tomato414941/truth-mines PR 154, merged 12 Dec 2026, file TruthMines/GilbreathConjecture/LinearThresholdSharpness.lean (1,089 lines, MIT licence). Lean v4.35.0 with Mathlib.
- **Headline theorem** chase\_hunter\_tao\_linear\_threshold\_sharpness: for every 0 < ε < 1/2 there is a product probability measure on ℕ → Fin 3 and independent X\_i with (1) X\_i ≤ ⌊(i+1)/2⌋ + 2⌊√(i+1)⌋ + 3 for all i; (2) P(X\_i ∈ A) ≤ 1 − ε for every i and every 2-separated A; (3) almost surely the left-diagonal entry is ≥ 3 for infinitely many rows.
- **Side lemma** eps\_of\_2\_separated\_le\_half: any distribution on ℕ has some 2-separated set of mass ≥ 1/2 (evens or odds), so ε ≤ 1/2 is forced. The construction therefore covers every allowed ε.

## How the construction works

It is short and, as far as I can check by hand, correct.

1. **Dominance inequality.** By the triangle inequality, a\_m ≤ (bottom-left entry of the triangle on a\_0…a\_m) + (sum of the right diagonal of the triangle on a\_0…a\_(m−1)). So if a\_m beats that right-diagonal sum by 3, the bottom-left entry is ≥ 3.
2. **Sparse spikes.** Block ends N\_r with N\_0 = 16 and N\_(r+1) = N\_r⁴. At each spike coordinate N\_(r+1) − 1 the value is 0, 1 (probability ε each) or n/2 + 2√n + 3 (probability 1 − 2ε). Every other coordinate is a fair 0/1 coin. Both laws pass the 2-separated test.
3. **Old history is cheap.** Everything before the current block has length L = N\_r and values ≤ 2L, so it adds at most 2L² = 2√N to the right-diagonal sum. That is what the 2√n term pays for.
4. **The binary block is half-cheap.** On 0/1 inputs the difference rule is XOR, the map from a binary block to its right diagonal is a bijection, and complementing gives at least half of all blocks a right-diagonal sum ≤ m/2.
5. **Borel–Cantelli.** Each block succeeds with probability ≥ (1 − 2ε)/2, blocks use disjoint coordinates, so infinitely many succeed almost surely.

## How solid it is

- grep finds no sorry, admit, axiom, native\_decide or extern in the three files the theorem depends on (Core, CroftBoundedGapPhaseTransition, LinearThresholdSharpness).
- The PR page shows both CI jobs passing at merge, and the maintainer approved after a round of fixes. None of those fixes touched this theorem.
- I could not compile it here: the build was blocked in this environment. So “it builds” rests on their CI, not on my own run. Running #print axioms on the theorem would settle it in a few minutes on a machine with the Mathlib cache.
- The PR title says it “resolves” the linear-threshold conjecture. That overstates it. It shows linear is the right order, with constant at most 1/2. It does not pin down the threshold.

## What is still open for Phase D

1. **The constant.** For fixed ε, CHT give some small δ(ε) for which the theorem holds. PR 154 shows it fails at slope 1/2. Nobody has the true threshold. Two concrete questions: can failure be forced at slope c < 1/2 (the XOR-diagonal argument cannot go below 1/2 with 0/1 filler, since the right diagonal of random bits averages m/2)? And how large can δ(ε) be made on the positive side? An explicit δ(ε) from CHT’s union bound, formalized, would be the cleanest first step.
2. **Natural models.** PR 154 uses an adversarial model: tiny gaps almost everywhere and huge spikes at super-sparse positions. For dense models, such as a\_n uniform on {0, …, ⌊cn⌋} or geometric with mean cn, the dominance trick does not work: the right-diagonal sum is about cn·Σ c\_i, which is at least of order cn·log n and swamps a\_n. For those models the gap is still δn versus 2^(n+1), exactly as in Remark 4.5, and it is tied to the decay of the c\_i (Phase C). This is the open half CHT meant, and it is where a genuine new result would sit.
3. **Remark 4.5’s piece-count lemma (old D1).** Still unformalized by anyone, as far as I found, but it no longer improves any bound. It is only worth doing as a short warm-up or for the book’s exposition.
4. **Reuse.** The file is MIT and self-contained on Mathlib. Tessella can depend on it or port it rather than re-prove it. Its gilbreathEntry is the same function as the plan’s val (0-indexed, absDiff recursion), so a bridge lemma is one line.

## An explicit δ(ε) (added 21 December)

The paper states Theorem 1.3 as "for every ε > 0 there exists δ > 0" and in §4 only takes "δ = δ(ε)
sufficiently small". Read from the arXiv HTML (v1), the one place δ is constrained is the end of
the proof: the bound 2^(δn)·(e/δ + e)^(2δn)·(1 − ε/3)^(n − i₀) must decay exponentially. Taking
logarithms, that holds whenever

    δ·(ln 2 + 2 + 2 ln(1 + 1/δ)) < −ln(1 − ε/3),

and the closed form **δ(ε) = ε / (10 ln(10/ε))** satisfies it for every ε in (0, 1] (checked
numerically on a grid of ε from 10⁻¹² to 1; at ε = 1/2 it is within 0.1% of the largest δ the
inequality allows). So an explicit δ(ε) is a short calculation the paper leaves out, not an open
problem. What is open is the true threshold.

To see the size: a_n uniform on {0, …, ⌊cn⌋} puts at most about half its mass on a 2-separated
set, so ε ≈ 1/2 and δ ≈ 0.0167. Theorem 1.3 then covers uniform gaps with c up to about 0.017,
while the simulations in [note 17](17-phase-d-dense-models.md) see no late failures up to c ≈ 0.9
and recurring failures from c ≈ 1.5, and PR 154 forces failure at slope 1/2 with an adversarial
model. Neither side of that factor of 50 is a matter of constants alone: the union bound counts
all towers of length δn, which is far more than occur.

## Suggested rewrite of Phase D

- **D1 (new):** import or port PR 154’s theorem and record it in the ledger as prior work, with the honest wording “linear order, constant ≤ 1/2”.
- **D2:** dense models. Start numerically: simulate uniform-on-{0..cn} gaps for a range of c and measure how often and how late the left diagonal leaves {0, 1}. That says whether failure for dense models starts at linear growth at all, before any proof effort.
- **D3:** explicit δ(ε) on the positive side, which needs Phase A6 (Theorem 1.3) first, or Arzeno’s repo. Done on paper above: δ(ε) = ε / (10 ln(10/ε)); not formalized.

## Sources

- [truth-mines PR 154](https://github.com/tomato414941/truth-mines/pull/154)
- [CHT preprint, arXiv 2607.08712](https://arxiv.org/abs/2607.08712): Theorem 1.3, the remark after Theorem 1.4, and Remark 4.5 (“cannot be replaced by 2^(n+1) … surprisingly difficult to narrow the gap”)
- [Dec 2026 scan](06-who-else-is-working.md) · [Lean plan, Phase D](02-lean-plan.md)
