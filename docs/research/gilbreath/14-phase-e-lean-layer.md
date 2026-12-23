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
| `proofs/Tessella/Proofs/Dynamics/GilbreathImage.lean` | The image of the map: the subset automaton, exact word counts and entropy for D = 2 and D = 3 (added 20 Dec) |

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
| `exists_semiconj_reduceMod_iff` | Reduction mod m ≥ 1 is a factor of the map only for m = 1, 2: for m ≥ 3 the rows `1, 0, 0, …` and `1, m, 0, …` agree mod m but their images start with 1 and m − 1 |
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
| `step_sensitiveOn_wallSet`, `step_not_isEquicontinuityPointOn_wallSet` | Relative to `Y` the map is still sensitive (window: columns 0 and 1), so `Y` has no equicontinuity points (added 20 Dec) |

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
- **Mod 2 is the only modular factor** (`exists_semiconj_reduceMod_iff`). The parity
  factor does not generalize: reduction mod m commutes with the map, for some map on
  ZMod m-sequences, exactly when m divides 2. The obstruction is the absolute value:
  |1 − 0| = 1 but |1 − m| = m − 1 ≡ −1. So the map has no shadow mod any m ≥ 3, and
  residue information about the gaps beyond their parity (for example half-gaps mod 3)
  is not carried through the triangle by any modular factor.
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
3. ~~Relative notions on `Y`.~~ Done (20 Dec): `IsEquicontinuityPointOn` and
   `SensitiveOn` in `CellularAutomaton.lean`, and `step_sensitiveOn_wallSet` in
   `Gilbreath.lean`. Past the head, a point of `Y` is twice a {0, 1} sequence and the
   map is twice rule 102 there (`val_one_wall`). So swapping a single 0 and 2 at column
   n + 1 changes column 1 at time n, by the parity argument on the halves. The map is
   sensitive relative to `Y` with a window of two columns, and has no equicontinuity
   points in `Y`, as note 07 argued. The word `1` freezes column 0 and nothing more.
4. Generalising the alphabet from `ℕ` to an arbitrary left-cancellative monoid, so
   the definitions sit next to Gangloff's Mathlib file and cover ℤ too. Not planned:
   upstreaming is not a goal.
5. The image entropy for D = 4 to 7 is now proved (below); D ≥ 8 is not.

## Garden-of-Eden words (computed; D = 2 and D = 3 proved)

[`orphans.py`](../../../workloads/gilbreath/phase-e/orphans.py) counts the image of the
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
| 4 | 7 | (x³ − 6x² + 9x − 3)(x⁴ − 7x³ + 13x² − 7x + 1) | log λ = 1.4794, λ = (7 + √5 + √(38 + 14√5))/4 | 1.6094 |
| 5 | 7 | (x − 1)(x⁶ − 13x⁵ + 60x⁴ − 121x³ + 106x² − 37x + 2) | log λ = 1.6972, λ ≈ 5.458713 | 1.7918 |
| 6 | 14 | x(x − 2)(x⁶ − 12x⁵ + 50x⁴ − 92x³ + 79x² − 34x + 6)(x⁶ − 11x⁵ + 37x⁴ − 48x³ + 30x² − 9x + 1) | log λ = 1.8077, λ ≈ 6.096228 | 1.9459 |
| 7 | 15 | irreducible, degree 15 (`poly7`) | log λ = 1.9750, λ ≈ 7.206748 | 2.0794 |

So for every D ≥ 2 the image has strictly smaller entropy than the full shift, which is
another way to see non-surjectivity, and the orphans have full density among long words.
The minimal orphans of length ≤ 5 number 7 (D = 2), 16 (D = 3), 59 (D = 4) and 128 (D = 5).
For D = 2 they are 212, 2012, 2102, 20012, 20102, 21002 and 21112, all of the form
2 … 2. `D, 1, D` is always among the shortest (for D = 4, `3, 2, 4` is another).

**Proved in Lean for D = 2 to 7** (`GilbreathImage.lean`, D ≤ 5 on 20 Dec, D = 6 and 7 on
23 Dec). For D = 5, 6 and 7 the polynomial in the table is the characteristic polynomial of the
automaton's transfer matrix, computed exactly from the reachable subsets. For D = 6 the subsets
fall into two strongly connected blocks; for D = 5 and D = 7 into one.

- `hasPreimage_iff_prefix`: a word has a bounded preimage word exactly when it is a prefix
  of the image of a sequence in {0, …, D}^ℕ. `hasPreimage_iff_ends`: exactly when the
  subset automaton never reaches the empty set.
- `imageCount_two`: for D = 2 the number of image words of length n is
  **F(2n + 3) − 2ⁿ** (Fibonacci numbers; 3, 9, 26, 73, …). The three states {0, 1, 2},
  {0, 2} and {1} give F(2n + 3) − 2ⁿ, F(2n + 2) and F(2n + 1) words.
  `tendsto_log_imageCount_two`: log(count)/n → 2 log φ = log φ².
- `imageCount_three_real`: for D = 3, 3·count = (2 + √3)ⁿ⁺¹ + (2 − √3)ⁿ⁺¹ − 2ⁿ
  (1, 4, 16, 62, 236, …), with states {0, 1, 2, 3}, {0, 3} and {1, 2}.
  `tendsto_log_imageCount_three`: log(count)/n → log(2 + √3).
- `tendsto_log_imageCount_four`: for D = 4, log(count)/n → log λ with
  λ = (7 + √5 + √(38 + 14√5))/4 ≈ 4.39026, the largest root of
  x² − ((7 + √5)/2)·x + 1 (note (7 + √5)/2 = φ² + 2). The seven states split into
  {0, 1, 2, 3, 4}, {0, 1, 3, 4}, {1, 2, 3}, which feed a closed block {0, 4}, {1, 3}, {2},
  {0, 2, 4} with polynomial x⁴ − 7x³ + 13x² − 7x + 1. No closed form is needed: an
  eigenvector for λ with entries in ℤ[λ], all in [1/2, 3] (`w4_eigen`, `w4_bounds`), gives
  λⁿ/6 ≤ count ≤ 6λⁿ by induction (`imageCount_four_bounds`), and
  `tendsto_log_div_of_bounds` turns such bounds into the limit.
- `stateCount_bounds_of_eigen`: the D = 4 argument as one general lemma. Given states
  indexed by a type, a transition table that agrees with the automaton, and a vector w with
  entries in [c₁, c₂] satisfying the eigenvector equations for λ, every count from state i lies
  between λⁿ·wᵢ/c₂ and λⁿ·wᵢ/c₁. A new D then needs only the table (checked by `decide`),
  the eigenvector equations and the entry bounds.
- `tendsto_log_imageCount_five`: for D = 5, log(count)/n → log λ with λ ≈ 5.458713. Here
  λ has no convenient radical form: it is defined as a root of the sextic
  x⁶ − 13x⁵ + 60x⁴ − 121x³ + 106x² − 37x + 2 in (5.45871, 5.45872), which exists by the
  intermediate value theorem (`exists_root_sextic5`). The eigenvector has entries in ℚ[λ] of
  degree at most 5, all in [1/2, 2] (`w5_eigen`, `w5_bounds`), so λⁿ/4 ≤ count ≤ 4λⁿ
  (`imageCount_five_bounds`). That λ is the sextic's largest root, and so the Perron root,
  is checked numerically only; the theorem does not need it, since any root with a positive
  eigenvector gives the growth rate.
- A brute-force check by `decide +kernel` confirms 26 image words of length 3 for D = 2,
  62 for D = 3, 120 for D = 4 and 207 for D = 5.
- `tendsto_log_imageCount_six` (23 Dec): for D = 6 the growth rate is λ ≈ 6.0962285, a root
  of the sextic x⁶ − 11x⁵ + 37x⁴ − 48x³ + 30x² − 9x + 1 in an interval of width 10⁻¹⁰. The
  fourteen states split into an upstream block of eight (polynomial
  x(x − 2)(x⁶ − 12x⁵ + 50x⁴ − 92x³ + 79x² − 34x + 6), largest root about 5.5515) feeding a
  closed block of six ({0, 6}, {1, 5}, {2, 4}, {3}, {0, 2, 4, 6}, {1, 3, 5}) with the sextic
  above. The closed block's root is the larger, so the eigenvector is positive on every state,
  and only a sextic is needed, not the degree-12 recurrence. Its entries lie in ℤ[λ] and in
  [2/5, 5/2], so λⁿ/7 ≤ count ≤ 7λⁿ (`imageCount_six_bounds`).
- `tendsto_log_imageCount_seven` (23 Dec): for D = 7 the fifteen states form one block and the
  characteristic polynomial (`poly7`) is irreducible of degree 15, λ ≈ 7.2067481. The eigenvector
  entries in the power basis of ℚ[λ] have terms up to about 10¹² that cancel to values in
  [0.66, 1.54], so λ is pinned to an interval of width 10⁻²¹; then the entries lie in [1/2, 2] and
  λⁿ/4 ≤ count ≤ 4λⁿ (`imageCount_seven_bounds`). The module builds in about 70 s and 3 GB.
- The states, tables and eigenvectors for D = 6 and 7 were generated by a script (sympy, exact
  arithmetic, not kept in the repository); the Lean proofs check every equation and bound, so
  nothing rests on the script.
- For D ≥ 8 the same route applies in principle. Whether the dominant polynomial stays small
  enough for the power-basis cancellation to be manageable was not checked.

The entropies are stated as the limit of log(count)/n, the usual definition for a subshift's
language; Mathlib's topological entropy for the image subshift is not used.
