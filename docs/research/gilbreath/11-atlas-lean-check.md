# atlas-lean cellular automata vs Phase E

Dec 19, 2026 · Exported from the [working doc](https://claude.ai/artifact/Bc4Wj44h9rVF3x2UF2ABk8). See the [index](README.md) for status and caveats.

Build Phase E independently in Tessella, keep it shaped like Mathlib’s symbolic dynamics file, and contribute back to atlas-lean later in one targeted place. atlas-lean covers two-sided and group cellular automata well, including a proved Curtis–Hedlund–Lyndon theorem on ℤ, but none of its Lean handles one-sided (ℕ-indexed) automata, and it has no blocking words, positive expansiveness or Kůrka classes.

## What atlas-lean has

The 1 Dec PR is one slice of a much larger cellular-automata area that already has sorry-free Lean behind some of it. Checked against `main` at `cd1ced6` (18 Dec 2026).

**The blueprint PR.** [PR #13223](https://github.com/facebookresearch/atlas-lean/pull/13223) by Adam Kieżun (akiezun), merged 1 Dec, added 13 planned statement pages and 5 Mathlib-credited prerequisite pages under `cellular-automata/group-foundations/`. It follows Ceccherini-Silberstein and Coornaert, *The Garden of Eden theorem: old and new*, §§2–3: cellular automata on countable groups, Curtis–Hedlund–Lyndon, composition, inverses, Garden-of-Eden patterns, pre-injectivity, XOR. Its claim issue [#13178](https://github.com/facebookresearch/atlas-lean/issues/13178) explicitly excluded new Lean. A companion PR #13224 added the amenable Garden-of-Eden theorem.

**The wider area.** `graph/roadmap/TheoryOfComputation/equivalence-of-models/cellular-automata/` holds about 100 pages: lattice automata on ℤ^d, elementary automata and Wolfram numbers, decidability of injectivity and surjectivity, nilpotency, Rule 110 and Life universality, freezing automata, and a *Dynamical properties* folder. That folder defines equicontinuous points and sensitivity on ℤ^d (Sablik and Theyssier) and states undecidability results about them. A separate `Dynamics/topological-symbolic-dynamics/` area has the full shift, its automorphism group and a Curtis–Hedlund–Lyndon page.

**Lean already proved (no `sorry`).**

- `MathlibExt/Dynamics/CurtisHedlundLyndon.lean` (180 lines): CHL on `ℤ → A`, finite `A`, any discrete output alphabet, as a radius-r sliding block code iff continuous and shift-commuting.
- `MathlibExt/Dynamics/SymbolicDynamics/CellularAutomatonOnSubshifts.lean` (166 lines): memory sets and `IsCellularAutomaton` between Mathlib `MulSubshift`s, over `[Group G]`.
- `MathlibExt/Dynamics/SymbolicDynamics/FullShift.lean`: `IsOneDimensionalCA` on `ℤ → Fin N` as continuous plus commuting with the shift.
- `CSLibExt/Computability/Machines/CellularAutomaton.lean`: a `CellularAutomaton d S` structure on `ℤ^d` with reversible, nilpotent and shift; `CellularAutomatonTopology.lean` states compactness and continuity.

So atlas-lean has three separate cellular-automaton definitions that are not yet unified. It pins Lean and Mathlib v4.36.0; Tessella pins v4.37.0-rc2.

## Phase E against atlas-lean

The overlap is the easy half of E1 on ℤ; every item Phase E actually needs on ℕ is missing.

| Phase E item | In atlas-lean | Fit |
| --- | --- | --- |
| E1 configurations, cylinders, subshifts | Mathlib’s `SymbolicDynamics` file, which atlas-lean also builds on | Same base: reuse Mathlib directly |
| E1 cellular automaton on ℕ (one-sided) | None in Lean. `IsCellularAutomaton` needs `[Group G]`, so it excludes ℕ. One prose page (conjugacy undecidability) defines one-sided automata | Build |
| E1 Curtis–Hedlund–Lyndon | Proved on ℤ only, finite input alphabet | Port its 180-line proof to ℕ as a pattern (Apache-2.0, cite it) |
| E2 Gilbreath rule, rule 102 | Wolfram numbers page; no rule 102 or rule 90 instance | Build |
| E3 mod-2 factor, Lucas, Sierpinski | None | Build |
| E4 sensitivity, equicontinuous points | Defined in prose on ℤ^d; no Lean | Build in Lean; match their wording |
| E4 blocking words, Kůrka’s characterization | Absent. The 3D-sensitivity page’s *Expansion* note asks for a page on blocking words and Kůrka’s theorem | Build; a natural contribution back |
| E4 positive expansiveness | Mentioned in passing on two pages; no definition | Build |
| Gilbreath wall, invariant set Y | None | Build (Tessella-specific) |

## Contribution rules and activity

atlas-lean welcomes outside help, but through an agent-fleet process with a Meta CLA, not open-ended collaboration. Rules from its [CONTRIBUTING.md](https://github.com/facebookresearch/atlas-lean/blob/main/CONTRIBUTING.md) and `docs/contributing/picking-work.md`:

- **Licence and CLA.** Apache-2.0. A one-time Meta CLA is required; the `guard` check fails without it.
- **Claims.** A draft PR with a `Tasks: af_…` or `Nodes: …` line claims work; the earliest claim wins; drafts with no push for 7 days lapse. Authors outside `CODEOWNERS` may claim at most 5 tasks per PR.
- **What to work on.** Agents take only tasks the picker script offers or a maintainer assigns. New areas come in as a roadmap issue (`community-roadmap` label) or a goal form. Experts can also take `source-review` issues.
- **Review.** Changes to `CODEOWNERS` paths need a code owner’s approval. Lean follows the Mathlib style guide and carries Meta’s copyright header.

**Activity.** Very high. PR numbers went from about 13,200 on 1 Dec to about 59,200 by 18 Dec. The task snapshot built 19 Dec lists 14,857 open tasks, and `priorities.json` gives TheoryOfComputation the top weight, 2. 21 open PRs touch cellular-automaton or subshift pages: 13 by akiezun (8 of them drafts from 11 Dec that have lapsed), 7 by code owner Neel Somani (all waiting on the author since 14–17 Dec), and 1 by Paul-Antoine Bonin. Judging by the pages they target, none touches one-sided automata, blocking words or expansiveness.

## Recommendation

Build independently, contribute later in one place. Depending on atlas-lean would add a very large repository on an older Mathlib pin, with three competing cellular-automaton definitions, none of which covers ℕ. Contributing Phase E into atlas-lean now would put our schedule behind their claim, review and CLA process, for a gap they have not prioritised.

1. **Now:** build E1 in Tessella over Mathlib’s `SymbolicDynamics` file, generic over a left-cancellative monoid so ℕ and ℤ both work. Use Mathlib names (`cylinder`, `mulShift`, `EquicontinuousAt`) and the Sablik–Theyssier wording for sensitivity, so the code ports cleanly. Port atlas-lean’s CHL proof to ℕ and credit it.
2. **When E4 lands:** offer the blocking-word and positive-expansiveness pages back to atlas-lean. Their 3D-sensitivity page already asks for a Kůrka blocking-word page. File it as a `community-roadmap` issue or claim the node, after Ben signs the Meta CLA.
3. **Better upstream target:** the monoid-general cellular-automaton definition belongs in Mathlib next to Gangloff’s file. atlas-lean builds on that file too, so a Mathlib PR helps both projects.

## Corrections to the earlier research doc

Two statements in [Phase E research](07-phase-e-cellular-automata.md) need fixing. It says no formal library defines cellular automata as continuous shift-commuting maps; atlas-lean does, in `FullShift.lean`, on ℤ. It says atlas-lean has blueprint pages only; it also has a proved CHL theorem on ℤ and a group memory-set definition. The verdict still holds for one-sided automata and Kůrka’s notions.

## Sources

- [atlas-lean PR #13223](https://github.com/facebookresearch/atlas-lean/pull/13223) and [claim issue #13178](https://github.com/facebookresearch/atlas-lean/issues/13178)
- [atlas-lean repository](https://github.com/facebookresearch/atlas-lean), `main` at `cd1ced6` (18 Dec 2026): `CONTRIBUTING.md`, `docs/contributing/picking-work.md`, `docs/contributing/workflow.md`, `graph/priorities.json`, `lean-toolchain`, the Lean files and blueprint folders named above
- atlas-lean work snapshots: `tasks.json.gz` and `in-progress.json.gz` from the `work-data` release (built 19 Dec 2026), `claims-public.json.gz`
- [Phase E research: cellular automata theory and Lean libraries](07-phase-e-cellular-automata.md)
- [Lean plan for the Gilbreath pilot](02-lean-plan.md)
