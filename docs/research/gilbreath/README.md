# Gilbreath research notes (December 2026)

> **Not independently verified.** These are working notes from one night of
> research on Gilbreath's conjecture, exported from working docs on
> 19 December 2026. Counts, dates, paper references and reviews of other
> people's repositories have not been checked by a second reader. Verify a
> claim against its primary source before it goes into the app, a chapter or a
> proof claim. The Lean pilot is now built in `proofs/` (see
> [Open work](#open-work), item 1); nothing is built in `app/` yet. The
> [research notes](../../RESEARCH.md) and the [roadmap](../../ROADMAP.md)
> remain the place for established direction.

Gilbreath's conjecture: write the primes in a row, take absolute differences,
and repeat. Every row after the first appears to start with 1. It is open
(Proth 1878, Gilbreath 1958). The notes below cover a proposed Number Theory
book on it, a Lean plan in five research phases (A to E), and what is already
known or done by others.

## Documents

Read them roughly in this order. Later documents correct earlier ones; where
they disagree, the later one wins (see [Corrections](#corrections-between-documents)).

| # | Document | What it is |
|---|----------|------------|
| 1 | [Book proposal](01-book-proposal.md) | *Number Theory II · Gaps Between Gaps*: seven chapters, Lean-emitted figures, corrections to the source video |
| 2 | [Lean plan](02-lean-plan.md) | Pilot module, six headline theorems, emitter, first-million-primes certificate, and research phases A to E |
| 3 | [Reading list](03-reading-list.md) | Sources by phase, with a build review of guido-91/proth-gilbreath-lean and notes on arXiv 2612.17568 |
| 4 | [Proof loop and Prover agent plan](04-proof-loop-prover-plan.md) | Prover agent, signature freeze, whole-project axiom scan, Gilbreath as the pilot |
| 5 | [Phase B data](05-phase-b-data.md) | Published verification data, and the obstruction-growth measurement nobody has made |
| 6 | [Who else is working](06-who-else-is-working.md) | December 2026 scan of Lean, computation and paper activity, by phase |
| 7 | [Phase E: cellular automata](07-phase-e-cellular-automata.md) | Mathlib symbolic dynamics, Kůrka classes of the Gilbreath map, wall vs blocking word |
| 8 | [Arzeno repo review](08-arzeno-repo-review.md) | Build and statement audit of LeonardoArzeno/gilbreath-lean4 (CHT Theorems 1.2, 1.3, 1.6) |
| 9 | [Ross constants](09-ross-constants.md) | Exact c₄–c₆, independent recomputation, decay data, cost of c₇ and c₈ (Phase C) |
| 10 | [Phase D after truth-mines PR 154](10-phase-d-after-pr-154.md) | Linear-threshold sharpness result and a rewritten Phase D |
| 11 | [atlas-lean check](11-atlas-lean-check.md) | atlas-lean's cellular-automata blueprint and Lean vs Phase E |
| 12 | [4 × 10¹⁸ certificate](12-certificate-4e18.md) | What the finite Lean proof assumes, a re-check, and deep parity-window statistics |
| 13 | [Faster constants algorithm](13-faster-constants-algorithm.md) | Compiled sign-cone search: exact c₇, c₈ estimate of about 430 core-hours |
| 14 | [Phase E in Lean](14-phase-e-lean-layer.md) | One-sided automata, Curtis–Hedlund–Lyndon on ℕ, and the Gilbreath map's Kůrka properties, proved |
| 15 | [Phase B: obstruction blocks to 10¹²](15-phase-b-obstruction-blocks.md) | Per-row zero runs and {0, d} stretches on the primes; where Theorem 1.6 could first apply |
| 16 | [Phase C: constants](16-phase-c-constants.md) | Every sign pattern occurs (proved), c₇ rechecked, exact c₈, decay Monte Carlo |
| 17 | [Phase D: dense models](17-phase-d-dense-models.md) | Uniform, geometric and power-law gap models: where failure starts, and why it is not dominance |
| 18 | [Antidiagonal completeness to 10¹²](18-antidiagonal-completeness.md) | The admissible window of next gaps is an interval for every odd prime below 10¹²; the criterion proved in Lean |
| 19 | [Folds, separation and towers](19-folds-and-towers.md) | Corner folds, the explicit hole, separation, CHT towers and their count in Lean, with provenance from Arzeno's repo |
| 20 | [The deterministic criterion](20-deterministic-criterion.md) | CHT Theorem 1.6 in Lean with constant 6 (paper 100, guido-91 17), windows that shrink with the scale, guido-91's list form, and the halved-gap reduction as an equivalence |
| 21 | [Can the hypotheses be met?](21-non-vacuity.md) | Explicit witnesses for the hypotheses of the uniform Theorem 1.6 (880 entries with M = 1; 20,597 entries up to 4 with M = 2), checked by the kernel; how the other research theorems are known not to be vacuous |
| 22 | [Phase D3: correlated prime models](22-phase-d-correlated-models.md) | Cramér and Granville models against the primes at 10⁹: Hardy–Littlewood correlations fix the gap residues but not the triangle's obstruction statistics; failures only in the first 16 half-gaps |
| 23 | [The probability layer](23-probability-layer.md) | Which "Theorem 1.2" is meant, the chain from the tower count to the Cramér model, the escape bound for one entry, and the conditioning step that is still missing |
| 24 | [The mod-4 census](24-mod-four-census.md) | The parity triangle graded by correlation order: runs match fair bits at every order to depth 4,096; the two-point mod-4 correlation decays like 1/(r log X) at every separation to 512; the triangle erases the structure by about row 1,000 |
| 25 | [Verification architecture](25-verification-architecture.md) | What a kernel-checked result does and does not establish: the three-questions frame, the junk-value hazard, non-vacuity as the defect class no checker catches, reachability over presence, and the replay — 432,682 declarations accepted by five independent kernels, two running `--verified` |
| 26 | [Linear functionals of a row](26-linear-functionals.md) | The cellwise no-go extended to linear weights in Lean, empty for odd modulus; no self-determining linear window functional for K ≤ 6, M ≤ 16, but by pigeonhole rather than arithmetic; the non-linear case left open |
| 27 | [The finite-mask reduction](27-finite-mask-reduction.md) | Yi Yu's two theorems read from source: no nonzero finite mask on the parity triangle is eventually constant, and a finite limsup in one interior column transfers leftward, so an eventual {0,2} bound in any one column gives the head — column-wise where this corpus is row-wise, and conditional on an unproved hypothesis |

Research programs are in the [Gilbreath workload](../../../workloads/gilbreath/),
organized by topic: constants, Phase B, Phase D, Phase E, meteors, witnesses,
and certificate analysis. The executable scanner and exact-constant tools are
built into the shared workload image; the Python analysis programs and their
dependencies are included there as well.

Figure values in the app must still come from Lean, per `AGENTS.md`.

## Main findings

**The triangle over the first million primes.** The largest gap is 154. Every
entry other than the leading 1 is 0, 1 or 2 by row 147: the last row with any
larger entry is row 146, and row 147 is 1 followed only by 0s and 2s all the
way across, so the wall lemma settles every later row. No meteor reached the
left wall.

**The video's 2ᵏ claim is wrong.** Breaking the pattern after the k-th prime
needs a gap of about k, not 2ᵏ, because a big gap loses about 1 per row (about
136 after the first 100 primes). The paper's 2^(k+1) remark is about gaps that
are *enough* to break it, not the minimum. Other corrections are in the
[proposal](01-book-proposal.md).

**The key paper.** Chase, Hunter and Tao,
[arXiv 2607.08712](https://arxiv.org/abs/2607.08712) (July 2026): the pattern
holds almost surely in the Cramér model, plus a deterministic criterion (it can
fail only through a long block of zeros or a very long {0, d} block).

**The field is crowded now.** Since about 1 December 2026:

- CHT Theorem 1.6 is formalized twice (guido-91, Arzeno). Arzeno also covers
  Theorems 1.2 and 1.3. Both builds were checked here and use only the
  standard axioms.
- Verification by direct computation reaches 1.5 × 10¹⁵ (Colonna), and a
  Lean-checked finite proof covers all primes below 4 × 10¹⁸. That proof's
  numerical inputs are hypotheses vouched for outside Lean.
- truth-mines PR 154 proves in Lean that CHT's growth hypothesis cannot be
  relaxed to gaps of about n/2. That lowers the failure side from 2^(n+1) to
  linear for adversarial models and supersedes the original Phase D.

**Constants cᵢ (Phase C).** Ross's exact c₄, c₅ and c₆ were recomputed
independently here and match digit for digit. Every sign pattern through depth
6 gives a full-dimensional cone, which corrects Ross's data file. A compiled
rewrite then produced exact **c₇ ≈ 0.491265850785812** (473-digit numerator,
exponential mass exactly 1, Monte Carlo agrees within 0.53 standard errors) in
0.64 core-hours. It puts c₈ at about 430 core-hours; real depth-8 shards later measured
about 650–950 ([Phase C](16-phase-c-constants.md)). kn1026/gilbreath-lab,
reported to be chasing c₇, stops at c₄ as of 19 Dec 2026 ([Phase C](16-phase-c-constants.md)). Ross's own
Monte Carlo data fit i·cᵢ ≈ 1.68 + 0.231·log₂ i better than a flat 1/i.

**New results of 19–20 December 2026** (notes 14–19):

- *Every sign pattern occurs*, at every depth (Lean, `every_sign_pattern_occurs`), so all
  2^(n(n+1)/2) sign cones are full-dimensional and exact methods cannot prune. c₂–c₇ were
  rechecked with a GMP fallback; c₇ is still unpublished (OEIS, kn1026 and Ross stop at
  c₆ or earlier). Exact **c₈ ≈ 0.316790805080467** (5,019-digit numerator and denominator,
  mass exactly 1, 2³⁶ cones, Monte Carlo within 1.3 standard errors; 1,056 core-hours,
  21 December).
- *Decay of cᵢ*: a 30,000-batch Monte Carlo to depth 16,384 shows i·cᵢ along powers of two
  rising faster than a + b log i (4.66 at i = 16,384, the increase per doubling still growing),
  and i = 3·2ᵏ matching i = 2ᵏ, against Ross's digit-sum model.
- *Phase B to 10¹²*: in 4,096 rows below 10¹² the longest zero run is 44 (row 2,577),
  {0, d} stretches reach 36, and every row above 480 is 0/1. The rows look like fair random
  bits: mean longest run 34.29 against 34.46 predicted. Below 10¹¹: zero runs stay at most 37 and {0, d} stretches
  at most 32; guido-91's window constant drifts upward like log s; and Chase–Hunter–Tao Theorem 1.6
  cannot certify anything below about p ≈ 6 × 10¹⁹ with guido-91's C₁ = 17, or about
  2.2 × 10¹⁹ with the C₁ = 6 of note 20, because its parameter chain needs
  N ≳ 2·C₁·L·32^M half-gaps.
- *Additive scales in Theorem 1.6*: the paper's R_m ≥ 4·R_{m−1} is not needed. With evenly
  spaced scales (`deterministic_criterion_uniform`, proved) N ≈ 6·L·M·8^M is enough, so the
  parameter conditions can be met near p ≈ 10¹³ (M = 9), inside the verified range. Its
  hypotheses (ii) and (iii) over the whole triangle remain unchecked there. Applying it at
  every large height needs the largest gap below x to be x^θ with θ < 1/3 (θ < 1/5 for the
  paper's chain); the best known is θ = 0.525, and 1/2 on RH ([note 20](20-deterministic-criterion.md)).
  Since 21 December the windows also shrink with the scale (`deterministic_criterion_geometric`,
  proved): at scale m the entries are at most 2^(M−m+1), so towers have fewer floors and the
  window needs only 3·L·8^(M−m+1). Then N ≈ 3.43·L·8^M + M·K is enough, and the parameter
  conditions can be met near p ≈ 5 × 10¹⁰ (M = 8). Since 23 December a sharper Lemma 5.8
  (`deterministic_criterion_sharp_geometric`, proved) gives N ≈ (3L + 2)/7·8^M + M·K, met near
  p ≈ 6–10 × 10⁹ (M = 8).
- *Antidiagonal completeness to 10¹²*: for every odd prime below 10¹² (37,607,912,016
  antidiagonals), the values of the next half-gap that keep the left diagonal in {0, 1} form the
  full interval [0, σ_n + 1], a strengthening of Gilbreath's conjecture previously checked to 10⁹.
  The criterion (Muney's Theorem 20) is proved in Lean (`complete_iff`), with the truncation
  step (`test_append`). Exact σ_n/n stays within 0.4988–0.5021 for n = 10⁴ … 10⁷.
- *Folds and towers in Lean* (note 19, 20 December): both corner folds in general position, an
  explicit hole when the completeness test fails, separation, Chase–Hunter–Tao's parentage,
  towers, large shadow and the count 2^D · C(n + D, D)², all on `val a i j`. Together: if
  a(t) ≤ D for t < n and the entry at (n − 1, 0) is at least 2, every a(m) with m < n lies in a
  2-separated set fixed by the entries on one side (`pinned_of_large_bottom`). The tower proofs are
  ported from Arzeno's repository at commit `ea8d7fc`.
- *The deterministic criterion in Lean* (note 20, 20 December): Chase–Hunter–Tao Theorem 1.6 on
  `val`, ported from Arzeno's proof, with R₀ ≥ 6·L·8^M in place of the paper's 100 (guido-91: 17).
  Lemma 5.7 is iterated at most 2^(M−1) times, not 2^M, and the count is no longer rounded up.
  guido-91's list form follows as a corollary. Gilbreath's conjecture is proved equivalent to
  every row over the halved gaps starting with 0 or 1 (`gilbreath_iff_halfGap_heads`); guido-91
  had the forward direction.
- *Phase D*: for dense random gaps, failure starts at linear growth (uniform on {0..cn} between
  c ≈ 1 and 1.5; geometric with mean cn from c ≈ 0.1), and PR 154's dominance mechanism explains
  only about 1% of the failures.
- *Phase E*: Sierpinski via Lucas, agreement with Mathlib's `EquicontinuousAt`, and the image of
  the Gilbreath map on {0, …, D}^ℕ is a sofic shift of entropy log φ² (D = 2) and log(2 + √3) (D = 3).
  Both entropies are now proved in Lean, from exact counts: F(2n + 3) − 2ⁿ image words of
  length n for D = 2, and ((2 + √3)ⁿ⁺¹ + (2 − √3)ⁿ⁺¹ − 2ⁿ)/3 for D = 3. Relative to the wall
  subshift the map is still sensitive, so it has no equicontinuity points there either.
- truth-mines PR 154 builds and its theorem uses only the standard axioms.

**Cellular automata (Phase E).** The Gilbreath map on {0,…,D}^ℕ is positively
expansive for D = 1 and sensitive but not positively expansive for D ≥ 2. The
wall is the finite shadow of a blocking word on a smaller invariant set.
Nobody, in any prover, has formalized one-sided automata with Kůrka classes,
blocking words or positive expansiveness. atlas-lean has two-sided and group
automata, including a proved Curtis–Hedlund–Lyndon theorem on ℤ.

## Open work

Each item names the document with the details.

1. **Pilot: built.** It differs from the [Lean plan](02-lean-plan.md) in one
   way: the theorems are stated on infinite sequences `a : ℕ → ℕ` (the
   `val a i j` array from the plan's shared foundation), not on lists, so
   Phase E can use them as they are. Lists are only for computing, and a bridge
   lemma (`row_eq_val`) links the two.
   - `proofs/Tessella/Exact/Gilbreath.lean`: Std-only definitions (`step`,
     `val`, `diffRow`, `row`, sieve, wall certificate, figure readings).
   - `proofs/Tessella/Proofs/Core/Gilbreath.lean`: in the ledger, `val_le`,
     `twoValued_xor` (stated as `if a = b then 0 else d`), `val_parity`,
     `primes_val_parity`, `wall_invariant`, `gilbreath_of_wall`, `wall_prefix`
     (the finite wall, proved from the invariant one plus locality) and
     `wallCertificate_sound`. Supporting lemmas: `val_congr` (locality),
     `val_add`, `row_eq_val`, `isPrimeB_iff`.
   - `proofs/Tools/EmitGilbreath.lean` (`emit_gilbreath`, run by
     `npm run build:figures`): `gilbreath-triangle.json`,
     `gilbreath-meteor.json`, `gilbreath-depth.json`. It fails if the wall
     certificate fails. No app code loads these files yet.
   - `proofs/Tests/Gilbreath.lean` checks the quoted numbers by running them:
     the millionth prime is 15,485,863; the largest gap is 154, after 4,652,353,
     at index 325,851; the triangle is a wall at depth 147 and not at depth 146.
   - Proof boundary: rows 1 to 147 over the first million primes come from an
     evaluation run by the tests and the emitter, not from a kernel check
     (`native_decide` would add an axiom the headline audit rejects). Every later row of
     that triangle follows from `wallCertificate_sound`. The `Array` sieve is
     checked against `isPrimeB` up to 10⁵ by test; it is not proved to equal
     `Nat.nth Nat.Prime`.
   - Phase E's shared foundation is started: `val`, locality and the invariant
     wall set. The parity formula is in `Dynamics/Sierpinski.lean`; folds, separation,
     parentage, towers and the tower count are in `GilbreathFolds.lean`,
     `GilbreathTowers.lean` and `GilbreathTowerCount.lean`
     ([note 19](19-folds-and-towers.md)).
2. **Book.** Pilot chapters 1, 2 and 4 of the [proposal](01-book-proposal.md)
   once the Lean module exists. Each chapter still needs its own pitch.
3. **Phase A.** Bridge built: `proofs/Tessella/Proofs/Core/GilbreathCHT.lean`
   restates guido-91's `diffList`, `diffIter`, `arr` and the three hypotheses of
   Theorem 1.6, and proves they agree with `val` (`arr_prefixList`,
   `noLongZeroBlock_iff`, `noShallowTwoValuedBlock_iff`). The criterion is now
   ported, from Arzeno's proof, in `GilbreathCriterion.lean` with R₀ ≥ 6·L·8^M, with
   guido-91's list form as a corollary, the halved-gap reduction as an equivalence, and a
   form with additive scales that drops R_m ≥ 4·R_{m−1}, and one with windows that
   shrink with the scale, which drops the factor M ([note 20](20-deterministic-criterion.md)).
   Added 23 Dec: a smaller margin in Lemma 5.8 (`goodBlock_small_or_huge_sharp`) cuts those
   windows by about 8 (`deterministic_criterion_sharp_geometric`, N ≈ (3L + 2)/7·8^M + M·K).
   Added 24 Dec: that margin now reaches all three scale-free forms —
   `deterministic_criterion_sharp_scalefree`, `_sharp_seq` and `_sharp_list` — each needing only
   R₀ ≥ `sharpWindow L 2^(M−1)` in place of R₀ ≥ 6·L·8^M, smaller by a factor of 6.9 to 16, with
   the comparison itself proved (`sharpWindow_le_six`). Their other hypotheses, R_m ≥ 4·R_(m−1)
   among them, are unchanged, so N still grows like 4^M·R₀ and the geometric windows remain the
   better route to a small N. The uniform form is sharpened too
   (`deterministic_criterion_sharp_uniform`, step `sharpDelta L K M`): at the witness parameters
   its length requirement falls from 878 to 174. That closes the deterministic side. The next
   deterministic constant is the 3 in 3L + 2, which note 20 now locates in Lemma 5.1/5.2's
   radius rather than in the iteration. The probability layer (Theorem 1.2) is now the main
   track — the "out of scope" lines in notes 19 and 20 are stale (24 Dec). Its chain, status and
   the obstruction in it are in [note 23](23-probability-layer.md). Both halves now exist in Lean:
   the real tower count (`card_towers_le_real`) and the escape bound for one entry
   (`sum_geomPmf_le_of_separated`, a new module `GilbreathEscape.lean`, 16th audited research
   module). Missing is the step that multiplies them — Proposition 4.1, which needs the escape
   bound *conditionally on the other entries* and so the project's first measure theory.
4. **Phase B.** Measured to 10¹² ([Phase B to 10¹²](15-phase-b-obstruction-blocks.md)).
   Below 10¹¹ zero runs stay at most 37 and {0, d} stretches at most 32 in the first 512 rows;
   the window constant drifts upward like log s; Theorem 1.6's parameters cannot be
   met below about p ≈ 2.2 × 10¹⁹ (constant 6; 6 × 10¹⁹ with 17), near 10¹³ with the
   additive scales of note 20, or near 5 × 10¹⁰ with its geometric windows. Antidiagonal
   completeness now checked to 10¹²
   ([note 18](18-antidiagonal-completeness.md)); `blocks.c` now streams and has run to
   10¹² with 4,096 rows: B_s = 36, longest zero run 44 (row 2,577), collapse row 480, row
   statistics matching fair bits (note 15). Still open: sampled
   windows out to 4 × 10¹⁸ ([certificate](12-certificate-4e18.md)).
5. **Phase C.** GMP fallback added; c₂–c₇ rechecked; every sign pattern is
   realizable, proved in Lean (`every_sign_pattern_occurs`). Exact c₈ ≈ 0.3167908050805
   computed in 2,000 shards (1,056 core-hours), with c(6) < c(7) > c(8) following the binary
   digit sum. OEIS A397880/A395556 still stop at n = 6, so c₇ and c₈ are unpublished there;
   submitting them is the user's call ([Phase C](16-phase-c-constants.md)).
6. **Phase D.** Dense models simulated ([Phase D: dense models](17-phase-d-dense-models.md)):
   failure starts at linear growth (uniform gaps on {0..cn} near c ≈ 1–1.5; geometric
   gaps fail in rare bursts already at c ≈ 0.06–0.1), and PR 154's dominance mechanism
   explains only about 1% of failures. Bursts are set off by gaps standing out above the
   recent maximum and need large values deep in the triangle; exponential tails keep
   producing such gaps at every scale, so geometric gaps very likely fail for every
   c > 0, with burst probability per dyadic bin roughly 0.6·e^(−0.35/c) (heuristic).
   Proved in Lean: one large gap V splits the triangle into a Pascal-mod-2 skeleton
   (entries V minus a small part) and the small part, so it returns to column 0 at every
   depth t with the bits of s among those of t, failing there while V beats the small
   part by 2. How fast the small part grows (half the depth on every i.i.d. background
   tried) is not proved; on the worst 0/1 background it reaches more than 3.2 times the depth (23 Dec, annealing at depth 2,016),
   growing with the binary digits of the depth through a proved restart at each power of two
   (`smallPart_restart`). Dense failures combine several gaps below that, but capping
   geometric gaps at 0.7 n removes all failures after n = 256, while 0.8 n does not. An
   explicit δ(ε) = ε / (10 ln(10/ε)) follows from the
   last inequality of CHT's proof ([Phase D](10-phase-d-after-pr-154.md)); for uniform
   gaps that covers slopes up to about 0.017, against no late failures up to 0.9 in the
   simulations. Still open: the true threshold and a failure proof for a dense model.
   Correlated models (D3): Granville's model matches the primes' gap residues, and zero
   runs, {0, d} stretches and failures look the
   same as in Cramér's model ([note 22](22-phase-d-correlated-models.md)).
7. **Phase E.** First layer built ([Phase E in Lean](14-phase-e-lean-layer.md)):
   one-sided automata over Mathlib's symbolic dynamics, Curtis–Hedlund–Lyndon on ℕ,
   rule 102, the parity factor, sensitivity, (non-)expansiveness, surjectivity and
   its failure for D ≥ 2, `1` blocking on the wall subshift, and the Sierpinski
   pattern from a single 1 via Lucas's theorem, and agreement of the cylinder
   notions with Mathlib's `EquicontinuousAt`. Added 20 Dec: sensitivity relative to
   the wall subshift (no equicontinuity points there), and the image's word counts and
   entropy for D = 2 and D = 3 (`GilbreathImage.lean`), and that reduction mod m is a
   factor only for m = 1, 2 (`exists_semiconj_reduceMod_iff`). The image entropy is
   proved for D = 4 (log λ, λ ≈ 4.39026), D = 5 (λ ≈ 5.458713, a root of a sextic), and,
   added 23 Dec, D = 6 (λ ≈ 6.0962285, a root of a sextic) and D = 7 (λ ≈ 7.2067481, a root of
   a degree-15 polynomial), through a general eigenvector lemma, `stateCount_bounds_of_eigen`.
   Still open: D ≥ 8. Upstreaming (a monoid-general version, pages for atlas-lean) is not a goal.
8. **Verified here.** truth-mines PR 154 (commit 4317f62) builds on Lean
   v4.35.0 and `#print axioms
   TruthMines.GilbreathConjecture.chase_hunter_tao_linear_threshold_sharpness`
   lists only `propext`, `Classical.choice` and `Quot.sound`. A web search on
   19 Dec 2026 found no other formalization of Remark 4.5.

## Corrections between documents

- The [proposal](01-book-proposal.md) and [Lean plan](02-lean-plan.md) predate
  the scans: Phase A is largely done elsewhere, and the verification record is
  far past Odlyzko's 3.34 × 10¹¹.
- The [Ross constants](09-ross-constants.md) note says nobody has c₇ and puts
  it at 160–320 core-hours. The [faster algorithm](13-faster-constants-algorithm.md)
  has since computed it in 0.64 core-hours.
- The [Arzeno review](08-arzeno-repo-review.md) keeps Phase D's 2^(n+1)
  target. [Phase D after PR 154](10-phase-d-after-pr-154.md) supersedes that.
- The [Phase E research](07-phase-e-cellular-automata.md) says no formal library
  defines cellular automata as continuous shift-commuting maps, and that
  atlas-lean has blueprint pages only. The [atlas-lean check](11-atlas-lean-check.md)
  corrects both; the gap for one-sided automata and Kůrka's notions stands.
- The [proposal](01-book-proposal.md) and [Lean plan](02-lean-plan.md) call the
  {0, d} rule "rule 90". It is rule 102 (centre xor right), as the
  [Phase E research](07-phase-e-cellular-automata.md) says and
  [Phase E in Lean](14-phase-e-lean-layer.md) proves.
- The [Phase E research](07-phase-e-cellular-automata.md) says the Gilbreath map is
  surjective on {0, …, D}^ℕ. That is false for D ≥ 2: the row `D, 1, D, …` has no
  preimage ([Phase E in Lean](14-phase-e-lean-layer.md), `gilbreathFin_not_surjective`).
- The [reading list](03-reading-list.md) quotes
  guido-91's window constant C ≈ 12–13 as a constant. It drifts upward with s at
  every window length ([Phase B to 10¹¹](15-phase-b-obstruction-blocks.md)).
- The [Ross constants](09-ross-constants.md) note offers "every sign pattern is
  realizable" as a possible lemma. It is now proved for all depths
  ([Phase C](16-phase-c-constants.md)).
- The [Ross constants](09-ross-constants.md) note fits Ross's Monte Carlo with
  i·cᵢ ≈ 1.68 + 0.231·log₂ i. With 30,000 batches to depth 16,384 the log form no
  longer fits for i ≥ 256: the curve bends upward ([Phase C](16-phase-c-constants.md)).
- Links to "the project files" in the exported documents now point at
  [workload source](../../../workloads/gilbreath/).
- The [faster algorithm](13-faster-constants-algorithm.md) note estimates c₈ at about
  430 core-hours from sampled subtrees, and its `gil.c` kept ray sets in 128-bit masks.
  Depth 8 has leaf cones with more than 128 rays (up to 135 seen), which crashed the first
  c₈ run; the masks are now 512 bits. Measured shards put c₈ at about 650–950 core-hours
  ([Phase C](16-phase-c-constants.md)).
- [Phase B to 10¹¹](15-phase-b-obstruction-blocks.md) first gave the longest zero run in
  512 rows below 10¹¹ as 36. The data say 37 (rows 161, 384, 404, 443); corrected there.
- The [Phase B data](05-phase-b-data.md) note lists antidiagonal completeness past 10⁹
  as open. It is now checked to 10¹²
  ([antidiagonal completeness](18-antidiagonal-completeness.md)).
