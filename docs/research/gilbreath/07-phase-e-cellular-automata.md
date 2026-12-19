# Phase E research: cellular automata theory and Lean libraries

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/NzcF7E2xyWSUfsrz2rPCcM). See the [index](README.md) for status and caveats.

Phase E should build its cellular-automaton layer on Mathlib’s symbolic dynamics file and Mathlib’s `EquicontinuousAt`, both already in the pinned Mathlib v4.37.0-rc2. No formal library anywhere defines cellular automata as continuous shift-commuting maps or Kůrka’s classes, so E1 and E4 are new work and a good upstream candidate. Two corrections to the plan: on {0, 1} the one-sided Gilbreath map is Wolfram’s rule 102, not rule 90; and on the full shift {0, …, D}^ℕ it has no blocking words at all. It is sensitive everywhere, through the parity factor, so E4’s real content is “sensitive but not positively expansive” plus a blocking statement on a smaller invariant set.

## Mathlib at the pinned version

Tessella pins Lean and Mathlib v4.37.0-rc2 (`proofs/lean-toolchain`, `proofs/lakefile.toml`). That Mathlib already contains `Mathlib/Dynamics/SymbolicDynamics/Basic.lean` (657 lines, Silvère Gangloff, [PR #28546](https://leanprover-community.github.io/archive/stream/287929-mathlib4/topic/Symbolic.20dynamics.3A.20new.20PR.html)). It works over any left-cancellative monoid, so one-sided configurations `ℕ → A` and two-sided `ℤ → A` are both covered. Mathlib master on 2026-12-19 has nothing more: no cellular automaton, sliding block code or Curtis–Hedlund–Lyndon file.

| Phase E needs | In Mathlib v4.37.0-rc2 | Verdict |
| --- | --- | --- |
| Configurations and the shift | `SymbolicDynamics.shift` / `mulShift`, `shift_add`, `continuous_mulShift` | Reuse |
| Cylinders (“agree on a finite window”) | `cylinder`, `mem_cylinder`, `isOpen_cylinder`, `isClosed_cylinder` | Reuse |
| Subshifts and invariant sets | `Subshift`, `Subshift.ofForbidden`, `subshift_of_finite_type`, `LanguageOn` | Reuse; {0, 2}^ℕ is a finite-type subshift |
| Equicontinuity points | `EquicontinuousAt (fun n => F^[n]) x` in `Topology/UniformSpace/Equicontinuity.lean` | Reuse; define Kůrka’s classes on top of it |
| Factor maps and conjugacy | `Function.Semiconj`, `Function.Commute` | Reuse for the mod-2 factor and the two-valued conjugacy |
| Pascal’s triangle mod 2 | Lucas’s theorem in `Data/Nat/Choose/Lucas.lean` (`choose_modEq_prod_range_choose`) | Reuse for the Sierpinski corollary |
| Cellular automaton, local rule, global map, CHL | None | Build |
| Sensitivity, positive expansiveness, blocking words | None | Build (short definitions) |
| Topological entropy | `Dynamics/TopologicalEntropy` (cover and net entropy) | Optional, later |

## Other formal libraries and who is active

None of the projects found formalizes Kůrka’s classes, blocking words or positive expansiveness, in Lean or any other prover. One project could overlap E1 soon.

| Project | What it has | Fit for Phase E |
| --- | --- | --- |
| [facebookresearch/atlas-lean PR #13223](https://github.com/facebookresearch/atlas-lean/pull/13223), merged 2026-12-01 | Blueprint pages only, no Lean proofs yet: cellular automata on countable groups, CHL, composition, inverses, Garden of Eden, pre-injectivity. Credits Mathlib’s symbolic dynamics file. | Watch. If they formalize CA on groups plus CHL, E1 should align with or reuse it. |
| [hediet/lean-cellular-automata](https://github.com/hediet/lean-cellular-automata) (Henning Dieterichs, [CSLib Zulip, Feb 2026](https://leanprover-community.github.io/archive/stream/513188-CSLib/topic/Formalization.20of.201D.20Cellular.20Automata.20Theory.html)) | About 9,300 sorry-free lines. Radius-1 CA on `ℤ → Q` with `δ : Q → Q → Q → Q`, used for language recognition (one-way vs two-way, real-time speedups, advice). No topology, CHL or Kůrka. Proposed for CSLib; no decision recorded. Licence not stated. | Don’t depend on it: it studies computation, not dynamics. Cite as related work. |
| [yjessliu/contractible-sft-lean](https://github.com/yjessliu/contractible-sft-lean) (Dec 2026, Apache-2.0) | Subshifts of finite type on groups, shift-commuting block maps, a finite-window continuity lemma for one map. | Not a CA library. Its finite-window lemma is a pattern to borrow. |
| Isabelle AFP, Coq | Searched; no cellular-automaton dynamics library found. | None |

On the theory side, [Audouard and Theyssier (Feb 2026)](https://arxiv.org/abs/2602.20623) show Kůrka’s dichotomy (sensitive or has equicontinuity points) holds on virtually-ℤ groups and fails on free groups. That matters for the tiling hand-off below.

## Where Gilbreath’s rule sits in Kůrka’s classification

The Gilbreath map F(x)ᵢ = |xᵢ − xᵢ₊₁| on X\_D = {0, …, D}^ℕ is a one-sided cellular automaton with neighbourhood {0, 1}. For D = 1 it is positively expansive (Kůrka class 4). For D ≥ 2 it is sensitive everywhere but not positively expansive (class 3). Each fact below has a short proof that fits Phase E.

1. **It is rule 102, not rule 90.** On {0, 1}, |a − b| = a xor b, so F is “centre xor right”, Wolfram’s rule 102 (its mirror image is rule 60). Rule 90 is “left xor right”. Rule 90 splits into two interleaved copies of rule 60 on the even and odd sublattices, so both draw Sierpinski’s triangle, but they are different maps. A [2017 Wolfram Summer School project](https://www.wolframcloud.com/objects/summerschool/pages/2017/DanielReynolds_TE) also matched Gilbreath tables to rule 102.
2. **Parity factor.** Since |a − b| ≡ a + b (mod 2), taking every entry mod 2 is a factor map from F onto rule 102. So the entry at column p, time t is Σₖ C(t, k)·xₚ₊ₖ mod 2.
3. **Sensitive at every point (D ≥ 1).** In that sum the coefficient of xₚ₊ₜ is C(t, t) = 1. So flipping the parity of the single entry at position t changes column 0 at time t, and every neighbourhood of every point holds such a change. Hence F has no equicontinuity points and no blocking word of any width at any position on the full shift. The argument never uses a bound on the entries, so it also works on ℕ^ℕ, where Kůrka’s compactness is not available.
4. **Not positively expansive (D ≥ 2).** For every m take x = 1^(m+1) 0 1 0 1 … and y = 1^(m+1) 2 1 2 1 …. They agree on columns 0 to m, differ, and have the same image (0^m 1 1 1 …). So their orbits agree on that window forever. (Equivalently: 0^∞ has D + 1 preimages and D^∞ has 2, while a positively expansive one-sided CA is conjugate to a full shift and so has a constant number of preimages, by Blanchard and Maass 1997.)
5. **Positively expansive (D = 1).** Rule 102 is permutive in its rightmost cell, the standard sufficient condition for one-sided positive expansiveness.
6. **Surjective.** From xᵢ = 0 the next entry yᵢ is always reachable, so every finite word has a preimage.

Items 2 and 3 were checked numerically on 2,000 random rows with D from 2 to 6 and 20 steps each.

## The pilot’s wall vs a blocking word

The wall is the finite-length shadow of a blocking word that exists only on a smaller invariant set, not on the full shift.

- **Kůrka’s blocking word.** For a CA with anticipation width 1, a word w is blocking if some column p is the same forever for every configuration that starts with w. In a one-sided CA that freezes columns 0 to p, since columns left of p depend only on w and column p. A point is an equicontinuity point exactly when blocking words occur in it infinitely far to the right.
- **The pilot’s wall** is the backward light cone. A prefix of length L fixes columns 0 to L − 1 − t at time t. Every word does this, so it is dependence, not blocking.
- **Odlyzko-type lemma.** If a row starts with 1 followed by k entries from {0, 2}, the next k rows start with 1, and the {0, 2} run shrinks by one per row. Checked on 2,000 random cases.
- **The exact relation.** Let Y = {0, 2}^ℕ ∪ 1·{0, 2}^ℕ. Y is closed, shift-invariant and F-invariant. On Y the word “1” is blocking at column 0, so “the left column stays 1 forever” is a true blocking statement relative to Y. On {0, 2}^ℕ, F is rule 102 scaled by 2, so even Y has no equicontinuity points: a single 1 can freeze only column 0.
- **Gilbreath’s conjecture in this language** says the prime-gap orbit keeps entering cylinders \[1u\] with ever longer {0, 2}-runs u. It is a statement about one orbit, not about F’s Kůrka class.

So E4 should prove: F is sensitive on X\_D (item 3 above), not positively expansive for D ≥ 2 (item 4), and “1” is blocking for F restricted to Y. The wall theorem is then the k-step version of the last result.

## Reuse vs build for E1 to E4

| Item | Reuse | Build | Notes |
| --- | --- | --- | --- |
| E1, general module | Mathlib `shift`, `cylinder`, `Subshift`, `continuous_mulShift`, product topology on `G → A` | `CellularAutomaton` over a left-cancellative monoid: a finite neighbourhood `Finset G`, a local rule, the global map, shift commutation, continuity (the easy direction of CHL) | One definition covers ℕ and ℤ. It is the most upstreamable piece, next to Gangloff’s file, and fits the roadmap’s “small reusable Mathlib contribution”. Check atlas-lean first. |
| E2, instances | `Fin (D + 1)` alphabets | The Gilbreath rule on `Fin (D + 1)`; rule 102 on `Fin 2` | Rename the plan’s “rule 90” to rule 102. |
| E3, conjugacies | `Function.Semiconj`, Lucas’s theorem | Two-valued conjugacy (`twoValued_xor`) and the mod-2 factor onto rule 102; Sierpinski from a single 1 | Add a rule-90 interleaving lemma only if the book wants the rule 90 picture. |
| E4, Kůrka’s notions | `EquicontinuousAt` | Definitions of sensitivity, positive expansiveness and blocking word; the three theorems in the previous section | Don’t formalize Kůrka’s general dichotomy first: the Gilbreath results don’t need it. |
| Hand-off to tilings | None | Keep E1’s local-rule layer on a neighbourhood function, separate from Mathlib’s `Subshift` | Mathlib’s file needs a monoid acting on itself. A tiling graph is not a group, so `TilingGraph` will need its own configuration space, and Kůrka’s dichotomy must be proved fresh there since it already fails on free groups. |

The parity argument makes E3 do double duty: the mod-2 factor from E3 is the whole proof of sensitivity in E4.

## Sources

- Tessella `docs/ROADMAP.md` (Dynamics series) and `docs/RESEARCH.md` section 4, at commit `ef7e217`
- [Lean plan for the Gilbreath pilot](02-lean-plan.md), Phase E
- Mathlib v4.37.0-rc2 and master (`490c4fe`, 2026-12-19): `Mathlib/Dynamics/SymbolicDynamics/Basic.lean`, `Topology/UniformSpace/Equicontinuity.lean`, `Data/Nat/Choose/Lucas.lean`
- [Zulip: Symbolic dynamics, new PR (#28546)](https://leanprover-community.github.io/archive/stream/287929-mathlib4/topic/Symbolic.20dynamics.3A.20new.20PR.html)
- [Zulip CSLib: Formalization of 1D cellular automata theory](https://leanprover-community.github.io/archive/stream/513188-CSLib/topic/Formalization.20of.201D.20Cellular.20Automata.20Theory.html)
- [hediet/lean-cellular-automata](https://github.com/hediet/lean-cellular-automata)
- [atlas-lean PR #13223](https://github.com/facebookresearch/atlas-lean/pull/13223)
- [yjessliu/contractible-sft-lean](https://github.com/yjessliu/contractible-sft-lean)
- [Audouard and Theyssier, On Kůrka’s dichotomy for cellular automata on groups (arXiv 2602.20623)](https://arxiv.org/abs/2602.20623)
- [Reynolds, Prime Difference Sequences and Cellular Automata (Wolfram Summer School 2017)](https://www.wolframcloud.com/objects/summerschool/pages/2017/DanielReynolds_TE)
- Blanchard and Maass, Dynamical properties of expansive one-sided cellular automata, Israel J. Math. 99 (1997) ([record](https://portal.mardi4nfdi.de/wiki/Item:Q1366859))
- Kůrka, Languages, equicontinuity and attractors in cellular automata, Ergodic Theory Dynam. Systems 17 (1997)
