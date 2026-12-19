# Arzeno’s Gilbreath Lean repo: review

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/RgmEyBaWYRTMCwMKRq4ZkY). See the [index](README.md) for status and caveats.

## Verdict

The repo is real, complete and checks out. [LeonardoArzeno/gilbreath-lean4](https://github.com/LeonardoArzeno/gilbreath-lean4) (Apache 2.0, last commit 8 Dec 2026, tag v1.0.0, [Zenodo DOI 10.5281/zenodo.24897426](https://doi.org/10.5281/zenodo.24897426)) builds cleanly here with no `sorry` and only Lean’s three standard axioms. It proves Chase–Hunter–Tao ([arXiv 2607.08712](https://arxiv.org/abs/2607.08712)) Theorems 1.2 and 1.6 faithfully, and Theorem 1.3 in a more general conditional form.

For our plan: Phase A and the shared foundation are done there, and the positive half of Phase D (pattern holds at growth δn) is done too. The negative half, Remark 4.5 with its 2^(n+1) failure threshold, is explicitly not formalized. That is still open, so Phase D keeps its original target.

## Build and audit

The full library builds in 60 seconds on 4 cores once Mathlib’s cache is in, with no warnings. The earlier block was the toolchain host: Lean 4.32.0 installs fine from GitHub releases, and Mathlib v4.32.0’s cache comes from an allowed host.

| Check | Result |
| --- | --- |
| Toolchain | Lean v4.32.0, Mathlib v4.32.0 (pinned in lake-manifest.json) |
| `lake build` | 3,579 jobs, success, 0 warnings |
| Size | 12 modules, 8,236 lines, plus 2 standalone files (both compile) |
| `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` | None in any source file |
| `#print axioms` on the 80 theorems in Verificacao.lean | All use only `propext`, `Classical.choice`, `Quot.sound` (some use fewer) |
| Extra spot checks (`proposicao_4_1_geral`, `fuga_indep`, `gilbreath_roda_primorial`) | Same standard axioms |
| Port to Tessella’s Lean v4.37.0-rc2 | Not tested: no prebuilt Mathlib for that version on any host this session can reach, and building Mathlib from source would take hours |

Identifiers are in Portuguese (torre = tower, fuga = escape, roda = wheel). The README also flags a gap in the paper’s proof of Lemma 5.7 and formalizes a repaired argument; the lemma’s statement is unchanged.

## Statements vs the paper

All three match the paper, up to 0-based indexing. Where the Lean form differs, it is at least as strong.

| Paper | Lean name (module) | How it compares |
| --- | --- | --- |
| Theorem 1.6, deterministic criterion | `GilbreathCHT.teorema_1_6` (CriterioDeterministico) | Same hypotheses (1.6)–(1.8) and (i)–(iii) as explicit inequalities; conclusion is the bottom-left entry ≤ 1. Requires N′ < N where the paper allows N′ ≤ N, which is harmless. Hypothesis (iii) covers blocks starting at column N′ or later in 0-based terms, so the Lean theorem assumes slightly less. |
| Theorem 1.2, Cramér model | `GilbreathCHT.teorema_1_2_cramer` (CramerGranville) | Exact: independent geometric variables with parameter 2/(2 + log(n+1)), the paper’s 2/(2 + log n) shifted to 0-based n, built as a Mathlib product measure. Unconditional. |
| Theorem 1.3, general random models | `GilbreathCHT.teorema_1_3_geral` (ContagemTorres) | Replaces independence with a conditional escape bound: given the other entries, an entry lands in a 2-separated set with probability at most 1 − ε after some index. This also covers the correlated wheel models. Independence plus the paper’s axiom (ii) implies it via `fuga_indep`, but the independent-variable version is not stated as its own theorem. δ is existential, not explicit. |
| Proposition 4.1, failure bound | `GilbreathCHT.proposicao_4_1_geral` | Same explicit bound 2^D (en/D + e)^(2D) × the square root of the product of the ρ\_i, under the conditional escape bound. |
| Section 3 lemmas 3.7–3.14 (inheritance, parentage, separation, towers, shadow) | `heranca_le`, `parentesco`, `separacao_*`, `existe_torre_atingida`, `torre_sombra_grande` (BaseCombinatoria) | All present. |
| Section 2 (continuous model, Theorem 1.4, the constants c\_i) | none | Not formalized (stated in the README and paper). |
| Remark 4.5, failure at growth 2^(n+1) | none | Not formalized (stated in the README and paper). |

Beyond the paper, the repo proves Gilbreath almost surely for wheel-correlated Cramér–Granville models and a slowly growing primorial wheel, plus structural facts about the wheel word. Those are Arzeno’s own results and go past anything in our plan.

## What it means for Phase D and the plan

Phase D’s original work is untouched, and its other half no longer needs doing. The threshold question sits between growth δn (pattern holds, now formalized by Arzeno) and growth 2^(n+1) (pattern fails, Remark 4.5, not formalized by anyone we know of).

- **D1 stays as planned.** The piece-count lemma (with a₁ … a\_(n−1) fixed, the bottom entry is piecewise linear in a\_n with at most 2^(n−1) pieces, none constant) is new work. It needs only the array definition, so it can start now.
- **Extend D1 to the whole remark.** The probabilistic step is short: each n fails with conditional probability at least 1/2, so failure happens infinitely often. Mathlib’s Lévy Borel–Cantelli (`MeasureTheory.ae_mem_limsup_atTop_iff`) covers it. That would make the first formal proof of both sides of the gap.
- **D2 gets a sharper target.** Arzeno’s δ is existential. Two concrete improvements are now well posed: an explicit δ(ε) extracted from Proposition 4.1, and any growth rate above δn where the pattern still holds.
- **Phase A and the shared foundation** (Theorem 1.6, Lemmas 3.7–3.14) are done there, as the project already noted. Phase C (the constants c\_i, Section 2) is also untouched by this repo.

**Reuse.** The licence is Apache 2.0, the same as Mathlib, so we can import or adapt it with credit. It pins Lean v4.32.0 while Tessella is on v4.37.0-rc2, so depending on it means a port across five Mathlib releases. I could not test that port here. The cheapest path for Phase D is our own small array module plus citing Arzeno’s Theorem 1.3, and porting only if we need his lemmas in our proofs.

One open question: whether anyone else has formalized Remark 4.5. The separate thread scanning Zulip and blogs is the place to confirm that.
