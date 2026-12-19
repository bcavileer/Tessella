# Who else is working on Gilbreath (Dec 2026 scan)

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/Qf7kBvLEsccDFksrXyknWn). See the [index](README.md) for status and caveats.

## Bottom line

The field went from quiet to crowded in two waves: Chase, Hunter and Tao’s preprint (arXiv 2607.08712, 9 July 2026), then a burst of GitHub activity from about 1 December 2026, much of it agent-assisted. Every one of our phases now has someone nearby. The least covered is **Phase E (a general cellular-automaton layer in Lean)**, and the most novel version of **Phase B (depth-by-depth obstruction block measurements)** still looks open. **Phase C is largely taken**, and **Phase D has a direct competitor** that is already merged.

**Lean Zulip:** quiet. A search of the public channels finds one Gilbreath thread: Steph Prime’s “Rule 102 applied to Gilbreath’s Conjecture” in #maths (12 Dec), announcing the 4 × 10^18 finite proof, with no replies. Nobody there has announced work on Theorem 1.6, the constants, the growth threshold or a CA library. No new Tao blog post on Gilbreath since 14 July, and no Lean mention in the comments of his July post. No talks on formalization turned up; the CHT preprint is still at v1.

## Overlap by phase

| Phase | Who is nearby | How close |
| --- | --- | --- |
| A · Theorem 1.6 | guido-91/proth-gilbreath-lean; LeonardoArzeno/gilbreath-lean4 plus MiguelPerezI’s PR; marktfahmy’s lean\_conjecture tree; truth-mines PR 154; hoodbroskillson (Odlyzko barrier lemma) | Done or nearly done by others, as we knew |
| B · Measuring obstructions | spl3001/gilbreath-gpu (per-chunk depth and settle-row data, 10^16 to 10^17); marktfahmy (10^17, Lean-proved verifier); sudodotslashsteph (conditional Lean wall to 4 × 10^18); lilian-miakito (10^16, plus a gap-bound method); Leszek1Matuszczyk (live run, 1.4 × 10^15); FatihSik (OEIS A393110 depths); QingCaiA (sharp observation depths, Lean); Sebastian Welk (“tame depths”, OEIS A402425, A403265) | Verification range and Odlyzko depth are thoroughly covered. Nobody I found publishes the longest zero block and longest {0, d} block per depth against Theorem 1.6’s hypotheses |
| C · Exact constants | Michael M. Ross (c₄, c₅, c₆ exact, OEIS A397880 and A395556, a digit-sum law c\_i ≈ C·λ^s₂(i)/i); kn1026/gilbreath-lab (agent lab re-deriving c₅, c₆, aiming at c₇ and the decay rate) | Largely taken. c₇ and a proof about decay are still open, but an agent lab is running daily on them |
| D · Growth threshold | truth-mines PR 154 (merged 12 Dec): “linear-growth threshold sharpness” for CHT Theorem 1.3 in pure-kernel Lean; Ross’s growth-threshold experiments; Perez Ibarra and Flores Rodriguez, arXiv 2612.17568 (Granville model, uses Arzeno’s tower lemmas) | Direct overlap. Read PR 154 before starting D |
| E · CA layer | sudodotslashsteph uses Rule 102 mod 2 inside its Lean proof; Barneyjm/givework-contrib PR 51 (Python CA view, Pascal-mod-2 verifier, block complexity); vincentkoc/solved-conjectures PR 1180 (columns are not automatic sequences, partly in Lean) | No general 1D CA library with blocking words found. Phase E looks open |

## Who is doing what

### Lean formalizations

- **LeonardoArzeno/gilbreath-lean4** (created 6 Dec). Random-model Theorems 1.2 and 1.3, wheel models; 80 theorems on standard axioms. MiguelPerezI rebuilt it independently, found the same Lemma 5.7 gap, sent nine errata for the CHT paper, and merged a “local escape” extension (PR 2, 8 Dec). Active collaboration.
- **guido-91/proth-gilbreath-lean** (created 14 Dec). Lean 4 + Mathlib of the CHT criterion and the reduction. Already known to us.
- **marktfahmy/proth-gilbreath** (pushed 16 Dec). 10^17 GPU run, a 58-module Lean soundness proof of the verifier, and 194 files / 1,035 theorems of “analytical reductions and structural obstructions”. Worth reading their PROVEN\_RESULTS.md before we write any Phase A or B lemma.
- **sudodotslashsteph/gilbreaths-wall-finite-proof-lean** (12 to 13 Dec). Lean theorem that a “complete census” sequence has leading 1s to row 9.6 × 10^16, which gives primes below 4 × 10^18. It trusts Jeff Sponaugle’s computation to 2.4 × 10^17 and gap tables as inputs. Uses Rule 102 and the CHT parentage lemma.
- **tomato414941/truth-mines PR 154** (merged 12 Dec, by an agent account). Pure-kernel Lean: parity reduction, Odlyzko trap, CHT results, a threshold sharpness result for Theorem 1.3, Croft’s bounded-gap problem.
- **QingCaiA/gilbreath-gap-tests** (12 Dec). Sharp “how late can it fail” depths for periodic gap words, in Lean.
- **hoodbroskillson/gilbreath-harness** (5 Dec). Claims a zero-sorry Lean proof of Odlyzko’s {0, 2} barrier lemma, plus SAT and Rust tooling. Small and unreviewed.
- **Agent swarms**: lefttosolve2/open-math-agents has dozens of Gilbreath PRs (Gilbreath.gilbreath\_conjecture.R1.H2 and so on), and lean4human / the-omega-institute have “Muney” finite-extension results. Volume is high and their own review issues show many trivial statements. Treat as noise unless one matches a lemma we need.

### Computation

- spl3001: all primes 10^16 to 10^17, 93.5 h on one RTX 5080, max depth 1199, per-chunk results published.
- lilian-miakito: 10^16 paper with Lean Diagonal.lean, and a prime-gap-bounds method with Russell Moore.
- Leszek1Matuszczyk: Raspberry Pi 5 run, 1.40 × 10^15 on 18 Dec, record depth 811; aims at 10^16 around 21 Jan.
- FatihSik: A393110 checked to 2.333 × 10^15, stopped when a(17) appeared elsewhere; A402424 extended to 10^6 terms.
- Sponaugle: cited as direct computation below 2.4 × 10^17 (I did not find his primary source).

### Papers and notes

- Perez Ibarra and Flores Rodriguez, arXiv 2612.17568 (10 Dec): the CHT result for Granville’s sieved model, with σₙ ≥ cn/log n. Code in ancillary files, no Lean.
- Ross, zenodo 21326025: empirical structure of the decay constants.
- Malcolm Christopher (figshare, 15 Dec), VIC·TORI diagonal compensation (academia.edu), Emmanuel Audigé’s concentration bound (blog comment, 24 Jul), Yi Yu (zenodo, 30 Nov, not formalized).
- ProofAtlas has a read-only Gilbreath collaboration page with suggested tasks, none claimed.

## What this means for our plan

1. **Phase A**: reuse, don’t rebuild. Depend on Arzeno’s repo or guido’s for Theorem 1.6, and keep our own work to the pilot’s wall lemmas and the bridge to their definitions.
2. **Phase B**: narrow it to what nobody publishes: longest zero block and longest {0, d} block per depth, set against Theorem 1.6’s hypotheses. spl3001’s per-chunk data and marktfahmy’s verifier could be our input instead of our own sieve.
3. **Phase C**: drop exact c₄ to c₆ (Ross has them). Only worth doing as a Lean-certified check of Ross’s values or a push to c₇, and kn1026 is already chasing c₇.
4. **Phase D**: read truth-mines PR 154 first; it may already contain the deterministic core of Remark 4.5.
5. **Phase E**: our clearest original contribution. Nothing general exists yet as far as this scan reaches (the separate Mathlib CA thread should confirm).

## Not checked

- Lean Zulip: only public channels were searched; private streams and DMs are not visible.
- I read READMEs and PR pages, not the Lean code, so claims like “zero sorry” are the authors’ own.

## Sources

- [CHT preprint](https://arxiv.org/abs/2607.08712) · [Tao’s post](https://terrytao.wordpress.com/2026/07/11/gilbreaths-conjecture-a-cramer-random-model-and-a-deterministic-analysis/)
- [Arzeno issue 1](https://github.com/LeonardoArzeno/gilbreath-lean4/issues/1) · [guido-91](https://github.com/guido-91/proth-gilbreath-lean) · [marktfahmy](https://github.com/marktfahmy/proth-gilbreath) · [sudodotslashsteph](https://github.com/sudodotslashsteph/gilbreaths-wall-finite-proof-lean) · [truth-mines PR 154](https://github.com/tomato414941/truth-mines/pull/154) · [hoodbroskillson](https://github.com/hoodbroskillson/gilbreath-harness) · [QingCaiA](https://github.com/QingCaiA/gilbreath-gap-tests)
- [spl3001](https://github.com/spl3001/gilbreath-gpu) · [lilian-miakito](https://github.com/lilian-miakito/gilbreath-conjecture-paper) · [Leszek1Matuszczyk](https://github.com/Leszek1Matuszczyk/gilbreath-postep) · [FatihSik](https://github.com/FatihSik/oeis)
- [Ross](https://github.com/michaelmross/Gilbreath) · [kn1026 lab](https://github.com/kn1026/gilbreath-lab) · [Granville-model paper](https://arxiv.org/abs/2612.17568) · [vincentkoc PR 1180](https://github.com/vincentkoc/solved-conjectures/pull/1180) · [ProofAtlas](https://www.proofatlas.ai/collaboration/gilbreaths-conjecture/)
