# Gilbreath research notes (December 2026)

> **Not independently verified.** These are working notes from one night of
> research on Gilbreath's conjecture, exported from working docs on
> 19 December 2026. Counts, dates, paper references and reviews of other
> people's repositories have not been checked by a second reader. Verify a
> claim against its primary source before it goes into the app, a chapter or a
> proof claim. Nothing here is built in `app/` or `proofs/` yet; the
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

Scripts and results are in [`scripts/`](scripts/):

- [`scripts/meteors/`](scripts/meteors/): `meteors.py` and its output over the
  first million primes.
- [`scripts/constants/`](scripts/constants/): `myci.py` (exact sign-cone
  recomputation of cᵢ), `sample7.py` (sampling and timing), exact c₅ and c₆
  (`d5.txt`, `d6.txt`), and [`fast/`](scripts/constants/fast/) with the C
  program `gil.c` and exact c₇ (`c7.txt`).
- [`scripts/certificate/`](scripts/certificate/): `analyze.py`, which rebuilds
  the 4 × 10¹⁸ certificate's parity windows from its shard release, and
  `result.json`. The 887 MB shard release itself is not included.

These scripts are research tools, not part of the build. Figure values in the
app must still come from Lean, per `AGENTS.md`.

## Main findings

**The triangle over the first million primes.** The largest gap is 154. Every
entry other than the leading 1 is 0, 1 or 2 by row 147: the last row with any
larger entry is row 146, and row 147 is 1 followed only by 0s and 2s all the
way across, so the wall lemma settles every later row
([output](scripts/meteors/output_1e6.txt)). No meteor reached the left wall.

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
0.64 core-hours. It puts c₈ at about 430 core-hours. Another project (kn1026)
was reported to be chasing c₇, so check before claiming priority. Ross's own
Monte Carlo data fit i·cᵢ ≈ 1.68 + 0.231·log₂ i better than a flat 1/i.

**Cellular automata (Phase E).** The Gilbreath map on {0,…,D}^ℕ is positively
expansive for D = 1 and sensitive but not positively expansive for D ≥ 2. The
wall is the finite shadow of a blocking word on a smaller invariant set.
Nobody, in any prover, has formalized one-sided automata with Kůrka classes,
blocking words or positive expansiveness. atlas-lean has two-sided and group
automata, including a proved Curtis–Hedlund–Lyndon theorem on ℤ.

## Open work

Each item names the document with the details.

1. **Pilot.** Build the Std-only exact module, the six headline theorems, the
   emitter and the first-million-primes certificate
   ([Lean plan](02-lean-plan.md)), possibly run under the Prover loop with
   the signature freeze and whole-project axiom scan landing first
   ([proof loop](04-proof-loop-prover-plan.md)).
2. **Book.** Pilot chapters 1, 2 and 4 of the [proposal](01-book-proposal.md)
   once the Lean module exists. Each chapter still needs its own pitch.
3. **Phase A.** Reuse Arzeno's or guido-91's formalization instead of
   rebuilding. Both pin older Lean (v4.32, v4.24) than Tessella's v4.37.0-rc2,
   and the port is untested.
4. **Phase B.** Measure the longest zero block and longest {0, d} block per
   depth on the primes, against Theorem 1.6's hypotheses. No one has published
   this. Inputs: a forked CPU engine to 10¹²–10¹³, plus sampled windows out to
   4 × 10¹⁸ from the certificate's shard headers
   ([Phase B](05-phase-b-data.md), [certificate](12-certificate-4e18.md)).
5. **Phase C.** Run c₈ (about 430 core-hours, around 7 hours on 64 cores) after
   adding a GMP fallback for 128-bit determinant overflow in `gil.c`. Submit c₇
   to OEIS A397880/A395556. Possible lemma: every sign pattern is realizable.
   Test the decay with larger Monte Carlo runs along powers of two
   ([constants](09-ross-constants.md), [faster algorithm](13-faster-constants-algorithm.md)).
6. **Phase D.** Import or port PR 154 as prior work, simulate dense models
   (uniform on {0..cn}) to see where failure starts, and aim for an explicit
   δ(ε) on the positive side ([Phase D](10-phase-d-after-pr-154.md)).
7. **Phase E.** Build a one-sided cellular-automaton layer over Mathlib's
   symbolic dynamics, port atlas-lean's CHL proof to ℕ, and prove the Kůrka
   facts above. Offer blocking-word pages to atlas-lean later. That needs a
   Meta CLA ([Phase E](07-phase-e-cellular-automata.md),
   [atlas-lean check](11-atlas-lean-check.md)).
8. **Not yet verified here.** Compile truth-mines PR 154 and run
   `#print axioms` on its theorem. Re-check whether anyone else has formalized
   Remark 4.5.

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
- Links to "the project files" in the exported documents now point at
  [`scripts/`](scripts/).
