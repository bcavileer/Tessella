# Phase E in Lean: one-sided automata and the Gilbreath map

Dec 19, 2026 · Lean results, built and audited in this repository. See the
[index](README.md) for status and caveats.

Phase E's first layer is built: a one-sided cellular-automaton module on
Mathlib's symbolic dynamics, the one-sided Curtis–Hedlund–Lyndon theorem, and
the Gilbreath map's place in Kůrka's picture. Every theorem below builds with
no `sorry` and depends only on `propext`, `Classical.choice` and `Quot.sound`.
`lake -d proofs exe check_headline_axioms` now audits every theorem in these
modules, not only ledger entries.

One claim in the [Phase E research](07-phase-e-cellular-automata.md) is wrong
and is corrected here: the Gilbreath map is **not** surjective on
{0, …, D}^ℕ for D ≥ 2.

## Files

| File | Holds |
| --- | --- |
| `proofs/Tessella/Proofs/Dynamics/CellularAutomaton.lean` | `OneSidedCA`, its global map, shift commutation, continuity, Curtis–Hedlund–Lyndon on ℕ, Kůrka's notions |
| `proofs/Tessella/Proofs/Dynamics/Gilbreath.lean` | The Gilbreath map as an automaton, rule 102, parity, sensitivity, expansiveness, surjectivity, the wall subshift |
| `proofs/Tessella/Proofs/Dynamics/Uniform.lean` | With a discrete uniformity on the alphabet, cylinder equicontinuity points are exactly Mathlib's `EquicontinuousAt` points of the iterates |
| `proofs/Tessella/Proofs/Dynamics/Sierpinski.lean` | Lucas's theorem at 2 (`choose_mod_two_eq_one_iff`), and the triangle over a single 1 (`val_single_eq_one_iff`) |

The library is `Tessella.Proofs.Dynamics` (in `proofs/lakefile.toml` and the
default targets). These are research results, not chapter claims, so they are not
in the headline ledger.

## General layer

- `OneSidedCA A`: anticipation `r` and a local rule on `Fin (r + 1) → A`.
  `global_shift` gives commutation with Mathlib's `SymbolicDynamics.FullShift.shift`,
  and `continuous_global` gives continuity for a discrete alphabet.
- `curtis_hedlund_lyndon`: for finite discrete `A` and discrete `B`, a map
  `(ℕ → A) → (ℕ → B)` is a one-sided sliding block code if and only if it is
  continuous and commutes with every shift. `exists_oneSidedCA` is the self-map
  corollary. The compactness argument follows atlas-lean's two-sided proof
  (`MathlibExt/Dynamics/CurtisHedlundLyndon.lean`). The one-sided version is
  simpler because windows are `{j, …, j + r}`.
- Kůrka's notions, defined with agreement on the first coordinates:
  `IsEquicontinuityPoint`, `Sensitive`, `PositivelyExpansive`, and `IsBlockingOn f Y w p m`.
  The last is a word `w` that freezes columns `p … p + m − 1` for points of `Y`;
  `IsBlocking` is the case `Y = univ`. `Sensitive.not_isEquicontinuityPoint`
  and `PositivelyExpansive.not_isEquicontinuityPoint` are the general links.
- Not done: proving these cylinder definitions equivalent to Mathlib's
  `EquicontinuousAt` for the product uniformity. That matters only for upstreaming.

## The Gilbreath map

| Theorem | Statement |
| --- | --- |
| `gilbreath_global`, `iterate_step` | The automaton `⟨1, |w 0 − w 1|⟩` on ℕ has global map `step`, and its `t`-th iterate is the pilot's `val · t` |
| `gilbreathFin_iterate_val` | Same on `Fin (D + 1)` (closed by `val_le`) |
| `wolframNumber_centre_xor_right`, `wolframNumber_left_xor_right` | Centre-xor-right is Wolfram rule 102; left-xor-right is rule 90 |
| `gilbreathFin_one_eq_rule102` | On {0, 1} the Gilbreath map *is* rule 102 |
| `step_twoValued` | On rows `d · x` with `x` in {0, 1}, the map is `d` times rule 102 |
| `parity_semiconj` | Reduction mod 2 is a factor map onto rule 102 |
| `pascal_iterate`, `parity_val`, `rule102_iterate` | Mod 2, the entry at time `t`, column `p` is `Σₖ C(t, k) x(p + k)` |
| `val_ne_of_parity_ne` | Separation: rows that agree on columns `p … p + t − 1` and differ in parity at `p + t` differ at time `t`, column `p` |
| `gilbreathFin_sensitive` (D ≥ 1), `gilbreath_sensitive` (ℕ^ℕ) | Sensitive at every point, with window 1 |
| `gilbreathFin_not_isEquicontinuityPoint` | No equicontinuity points |
| `gilbreathFin_not_isBlocking` | No word blocks any column on the full shift |
| `gilbreathFin_not_positivelyExpansive` (D ≥ 2) | Witness pair `1^(m+1)0101…` and `1^(m+1)2121…` |
| `gilbreathFin_one_positivelyExpansive` | Rule 102 is positively expansive (window 1) |
| `step_surjective`, `gilbreathFin_one_surjective` | Surjective on ℕ^ℕ and on {0, 1}^ℕ |
| `gilbreathFin_not_surjective` (D ≥ 2) | **Not** surjective: a row starting `D, 1, D` has no preimage |
| `wallSubshift`, `step_mapsTo_wallSet` | `Y = {0,2}^ℕ ∪ 1·{0,2}^ℕ` is a Mathlib `Subshift` (closed, shift-invariant), and the map sends it into itself |
| `isBlockingOn_wallSet` | On `Y`, the word `1` is blocking at column 0 |

## Corrections and observations

- **Surjectivity (note 07, item 6) is false for D ≥ 2.** The note argued that
  "from xᵢ = 0 the next entry is always reachable". But a preimage has to stay
  in {0, …, D}. For the row `D, 1, D, …` the entries above the first `D` must be
  `0` and `D`, and so must the entries above the second. The `1` between them
  would then need a neighbour at distance 1 from both 0 and D, which is
  impossible for D ≥ 2. The map is surjective on ℕ^ℕ, where entries can grow,
  and on {0, 1}^ℕ, where it is rule 102 and right-permutive. Because it is not
  surjective, the Gilbreath map on {0, …, D}^ℕ (D ≥ 2) has Garden-of-Eden words.
  `D, 1, D` is a shortest one: every word `a, b` of length 2 has the preimage `a, 0, b`.
- **Rule 102, not rule 90**, is now a theorem (`gilbreathFin_one_eq_rule102`,
  with the Wolfram numbers computed by `decide`). The pilot's docstrings say this.
- **The wall and blocking words, exactly.** `isBlockingOn_wallSet` is the
  invariant-set statement. `Tessella.Proofs.Gilbreath.wall_prefix` is its finite
  shadow: a wall of length m holds the head for m rows. `gilbreathFin_not_isBlocking`
  shows that no such statement holds on the full shift, so the wall is a property
  of an orbit inside `Y`, not of the map.

## Still open in Phase E

1. ~~The equivalence with Mathlib's `EquicontinuousAt`.~~ Done in `Uniform.lean`: the
   window relations form a basis of the product uniformity when `A` has a discrete
   uniformity (`mem_uniformity_iff_windowRel`), so `IsEquicontinuityPoint f x ↔
   EquicontinuousAt (fun t => f^[t]) x`, and sensitive maps have no Mathlib
   equicontinuity points (`Sensitive.not_equicontinuousAt`).
2. ~~Sierpinski's triangle from a single 1.~~ Done in `Sierpinski.lean`: from a single
   1 at column q, the entry at depth t, column p is 1 exactly when p ≤ q ≤ p + t and
   the binary digits of q − p are among those of t (`val_single_eq_one_iff`, from
   Mathlib's Lucas congruence via `choose_mod_two_eq_one_iff`, C(n, k) odd iff
   k &&& n = k).
3. Relative notions on `Y`: whether `Y` has equicontinuity points (note 07 says
   no; not proved here).

## Garden-of-Eden words (computed, not in Lean)

[`scripts/phase-e/orphans.py`](scripts/phase-e/orphans.py) counts the image of the
Gilbreath map on {0, …, D}^ℕ. A word w has a preimage iff some x₀ … x_L in {0, …, D}
has |xᵢ − xᵢ₊₁| = wᵢ; the set of possible xᵢ evolves deterministically, so the image is a
sofic shift presented by an automaton on subsets of {0, …, D}. The image-word counts
satisfy linear recurrences (found by Berlekamp–Massey on 40–60 terms), whose largest
root gives the entropy of the image:

| D | reachable subsets | characteristic polynomial | entropy of the image | log(D + 1) |
| --- | --- | --- | --- | --- |
| 1 | – | x − 2 | log 2 (surjective) | 0.693 |
| 2 | 3 | (x − 2)(x² − 3x + 1) | log φ² = 0.9624 | 1.0986 |
| 3 | 3 | (x − 2)(x² − 4x + 1) | log(2 + √3) = 1.3170 | 1.3863 |
| 4 | 7 | degree 7, largest root 4.390257 | 1.4794 | 1.6094 |
| 5 | – | degree 6, largest root 5.458713 | 1.6972 | 1.7918 |
| 6 | – | degree 12, largest root 6.096228 | 1.8077 | 1.9459 |

So for every D ≥ 2 the image has strictly smaller entropy than the full shift, which is
another way to see non-surjectivity, and the orphans have full density among long words.
The minimal orphans of length ≤ 5 number 7 (D = 2), 16 (D = 3), 59 (D = 4) and 128 (D = 5).
For D = 2 they are 212, 2012, 2102, 20012, 20102, 21002 and 21112, all of the form
2 … 2. `D, 1, D` is always among the shortest (for D = 4, `3, 2, 4` is another). The recurrences are fitted, not proved: the
subset automaton gives them exactly and could be checked in Lean by `decide` on its
transfer matrix.
4. Generalising the alphabet from `ℕ` to an arbitrary left-cancellative monoid, so
   the definitions sit next to Gangloff's Mathlib file and cover ℤ too.
