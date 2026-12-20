module

public import Tessella.Proofs.Core.Gilbreath
public import Tessella.Proofs.Core.GilbreathCriterion
public import Tessella.Proofs.Dynamics.CellularAutomaton
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic

/-!
# The Gilbreath map as a one-sided cellular automaton

The Gilbreath map {lit}`G x j = |x j - x (j + 1)|` is the pilot's
{lit}`Tessella.Exact.Gilbreath.step`. This file places it in Kůrka's picture:

* it is a one-sided cellular automaton with anticipation 1, on {lit}`ℕ` and on
  {lit}`{0, …, D}` ({lit}`gilbreathFin`, invariant by non-growth);
* on {lit}`{0, 1}` it is Wolfram's rule 102 (centre xor right), not rule 90; on
  {lit}`{0, d}`-valued rows it is {lit}`d` times rule 102;
* reduction mod 2 is a factor map onto rule 102, and the entry at time {lit}`t`,
  column {lit}`p` is {lit}`Σ C(t, k) x (p + k)` mod 2;
* it is sensitive at every point, on {lit}`{0, …, D}^ℕ` for {lit}`D ≥ 1` and on
  {lit}`ℕ^ℕ`; so it has no equicontinuity points and no blocking words;
* it is positively expansive for {lit}`D = 1` and not for {lit}`D ≥ 2`;
* it is surjective on {lit}`ℕ^ℕ` and on {lit}`{0, 1}^ℕ`, and *not* surjective on
  {lit}`{0, …, D}^ℕ` for {lit}`D ≥ 2`: the word {lit}`D, 1, D` has no preimage;
* the set of sequences in {lit}`{0, 2}^ℕ ∪ 1·{0, 2}^ℕ` is a subshift invariant
  under the map, and on it the word {lit}`1` is blocking at column 0;
* relative to that subshift the map is still sensitive, with a window of two columns, so it
  has no equicontinuity points there either.
-/

@[expose] public section

namespace Tessella.Dynamics.Gilbreath

open SymbolicDynamics.FullShift Tessella.Exact.Gilbreath Tessella.Proofs.Gilbreath

/-! ## The automata -/

/-- The Gilbreath rule on the alphabet {lit}`ℕ`. -/
def gilbreath : OneSidedCA ℕ := ⟨1, fun w => absDiff (w 0) (w 1)⟩

theorem gilbreath_global : gilbreath.global = step := by
  funext x j
  simp [OneSidedCA.global, gilbreath, step]

theorem iterate_step (x : ℕ → ℕ) (t : ℕ) : step^[t] x = val x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem absDiff_lt {D : ℕ} (a b : Fin (D + 1)) : absDiff a b < D + 1 :=
  Nat.lt_succ_of_le (absDiff_le (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt))

/-- The Gilbreath rule on the alphabet {lit}`{0, …, D}`. -/
def gilbreathFin (D : ℕ) : OneSidedCA (Fin (D + 1)) :=
  ⟨1, fun w => ⟨absDiff (w 0) (w 1), absDiff_lt _ _⟩⟩

theorem gilbreathFin_global_val {D : ℕ} (x : ℕ → Fin (D + 1)) (j : ℕ) :
    ((gilbreathFin D).global x j : ℕ) = absDiff (x j) (x (j + 1)) := by
  simp [OneSidedCA.global, gilbreathFin]

/-- Orbits of {lit}`gilbreathFin D` are the triangles of the pilot. -/
theorem gilbreathFin_iterate_val {D : ℕ} (x : ℕ → Fin (D + 1)) (t j : ℕ) :
    (((gilbreathFin D).global^[t] x) j : ℕ) = val (fun i => (x i : ℕ)) t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', gilbreathFin_global_val, ih, ih]; rfl

/-- Rule 102 on {lit}`ZMod 2`: the new cell is the sum of the cell and its right neighbour. -/
def rule102 : OneSidedCA (ZMod 2) := ⟨1, fun w => w 0 + w 1⟩

theorem rule102_global_apply (x : ℕ → ZMod 2) (j : ℕ) :
    rule102.global x j = x j + x (j + 1) := by
  simp [OneSidedCA.global, rule102]

/-- The Wolfram number of an elementary (radius-1, two-sided) rule on {lit}`{0, 1}`:
the sum of {lit}`2 ^ (4 l + 2 c + r)` over the neighbourhoods {lit}`(l, c, r)` mapped to 1. -/
def wolframNumber (f : Bool → Bool → Bool → Bool) : ℕ :=
  ∑ i : Fin 8, if f (i.val / 4 % 2 == 1) (i.val / 2 % 2 == 1) (i.val % 2 == 1) then 2 ^ i.val else 0

/-- "Centre xor right" is Wolfram's rule 102; "left xor right" is rule 90. -/
theorem wolframNumber_centre_xor_right : wolframNumber (fun _ c r => c != r) = 102 := by decide

theorem wolframNumber_left_xor_right : wolframNumber (fun l _ r => l != r) = 90 := by decide

/-- On {lit}`{0, 1}` the Gilbreath map is rule 102 ({lit}`ZMod 2` is {lit}`Fin 2`). -/
theorem gilbreathFin_one_eq_rule102 : (gilbreathFin 1).global = rule102.global := by
  funext x j
  have h : ∀ a b : Fin 2, (⟨absDiff a b, absDiff_lt a b⟩ : Fin 2) = (a + b : ZMod 2) := by decide
  exact h _ _

/-- On {lit}`{0, d}`-valued rows the Gilbreath map is {lit}`d` times rule 102. -/
theorem step_twoValued (d : ℕ) (x : ℕ → ZMod 2) :
    step (fun j => d * (x j).val) = fun j => d * (rule102.global x j).val := by
  funext j
  rw [rule102_global_apply]
  simp only [step]
  have t : ∀ a b : ZMod 2, (a.val = 0 ∧ b.val = 0 ∧ (a + b).val = 0) ∨
      (a.val = 0 ∧ b.val = 1 ∧ (a + b).val = 1) ∨ (a.val = 1 ∧ b.val = 0 ∧ (a + b).val = 1) ∨
      (a.val = 1 ∧ b.val = 1 ∧ (a + b).val = 0) := by decide
  rcases t (x j) (x (j + 1)) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    simp [absDiff, h1, h2, h3]
  omega

/-! ## Parity -/

theorem cast_absDiff (a b : ℕ) : ((absDiff a b : ℕ) : ZMod 2) = a + b := by
  unfold absDiff
  split_ifs with h
  · rw [Nat.cast_sub h, CharTwo.sub_eq_add, add_comm]
  · rw [Nat.cast_sub (by omega), CharTwo.sub_eq_add]

/-- Reduction mod 2 of every entry. -/
def parity (x : ℕ → ℕ) : ℕ → ZMod 2 := fun j => (x j : ZMod 2)

/-- Reduction mod 2 is a factor map from the Gilbreath map onto rule 102. -/
theorem parity_semiconj : Function.Semiconj parity step rule102.global := by
  intro x
  funext j
  simp [parity, step, rule102_global_apply, cast_absDiff]

/-- Reduction mod {lit}`m` of every entry. -/
def reduceMod (m : ℕ) (x : ℕ → ℕ) : ℕ → ZMod m := fun j => (x j : ZMod m)

/-- Reduction mod {lit}`m ≥ 1` is a factor of the Gilbreath map exactly when {lit}`m` divides 2:
some map {lit}`G` on {lit}`ZMod m`-sequences satisfies {lit}`reduceMod m ∘ step = G ∘ reduceMod m`
if and only if {lit}`m = 1` or {lit}`m = 2`. For {lit}`m ≥ 3` the rows {lit}`1, 0, 0, …` and
{lit}`1, m, 0, …` agree mod {lit}`m`, but their images start with {lit}`1` and {lit}`m - 1`. So
mod 2 is the only nontrivial modular shadow of the map. -/
theorem exists_semiconj_reduceMod_iff {m : ℕ} (hm : m ≠ 0) :
    (∃ G : (ℕ → ZMod m) → ℕ → ZMod m, Function.Semiconj (reduceMod m) step G) ↔ m ∣ 2 := by
  constructor
  · rintro ⟨G, hG⟩
    let x : ℕ → ℕ := fun j => if j = 0 then 1 else 0
    let y : ℕ → ℕ := fun j => if j = 0 then 1 else if j = 1 then m else 0
    have hxy : reduceMod m x = reduceMod m y := by
      funext j
      rcases Nat.lt_trichotomy j 1 with h | rfl | h
      · simp [reduceMod, x, y, show j = 0 by omega]
      · simp [reduceMod, x, y]
      · simp [reduceMod, x, y, show j ≠ 0 by omega, show j ≠ 1 by omega]
    have h0 := congrFun ((hG x).trans ((congrArg G hxy).trans (hG y).symm)) 0
    simp only [reduceMod] at h0
    have h1 : step x 0 = 1 := by show absDiff 1 0 = 1; rfl
    have h2 : step y 0 = m - 1 := by show absDiff 1 m = m - 1; unfold absDiff; split_ifs <;> omega
    rw [h1, h2, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub] at h0
    have h3 : ((2 : ℕ) : ZMod m) = 0 := by
      rw [show ((2 : ℕ) : ZMod m) = 1 + 1 by push_cast; ring]; nth_rw 1 [h0]; ring
    exact (ZMod.natCast_eq_zero_iff 2 m).1 h3
  · intro h
    rcases (Nat.dvd_prime Nat.prime_two).1 h with rfl | rfl
    · exact ⟨id, fun _ => Subsingleton.elim _ _⟩
    · exact ⟨rule102.global, parity_semiconj⟩

/-- Pascal's rule iterated: any array with {lit}`u (t+1) p = u t p + u t (p+1)` is a
binomial sum of its top row. -/
theorem pascal_iterate {R : Type*} [CommSemiring R] (u : ℕ → ℕ → R)
    (h : ∀ t p, u (t + 1) p = u t p + u t (p + 1)) (t p : ℕ) :
    u t p = ∑ k ∈ Finset.range (t + 1), (t.choose k : R) * u 0 (p + k) := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
    rw [h, ih p, ih (p + 1), Finset.sum_range_succ' _ (t + 1)]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
      Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
    rw [Finset.sum_range_succ' (fun k => (t.choose k : R) * u 0 (p + k)),
      Finset.sum_range_succ (fun k => (t.choose (k + 1) : R) * u 0 (p + (k + 1)))]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul]
    have e : ∀ k, p + 1 + k = p + (k + 1) := fun k => by omega
    simp only [e]
    ring

/-- The parity formula: mod 2, the entry at time {lit}`t`, column {lit}`p` is
{lit}`Σ C(t, k) x (p + k)`. -/
theorem parity_val (x : ℕ → ℕ) (t p : ℕ) :
    ((val x t p : ℕ) : ZMod 2) =
      ∑ k ∈ Finset.range (t + 1), (t.choose k : ZMod 2) * (x (p + k) : ZMod 2) :=
  pascal_iterate (fun t p => ((val x t p : ℕ) : ZMod 2))
    (fun t p => by simp [cast_absDiff]) t p

/-- The same formula for rule 102 itself. -/
theorem rule102_iterate (x : ℕ → ZMod 2) (t p : ℕ) :
    (rule102.global^[t] x) p = ∑ k ∈ Finset.range (t + 1), (t.choose k : ZMod 2) * x (p + k) := by
  refine pascal_iterate (fun t p => (rule102.global^[t] x) p) (fun t p => ?_) t p
  simp only [Function.iterate_succ_apply', rule102_global_apply]

/-- Separation: if two rows agree on columns {lit}`p, …, p + t - 1` and their entries
at column {lit}`p + t` have different parity, their entries at time {lit}`t`,
column {lit}`p` differ. -/
theorem val_ne_of_parity_ne {x y : ℕ → ℕ} {t p : ℕ} (hagree : ∀ k < t, x (p + k) = y (p + k))
    (hpar : (x (p + t) : ZMod 2) ≠ y (p + t)) : val x t p ≠ val y t p := by
  intro heq
  have h := congrArg (Nat.cast : ℕ → ZMod 2) heq
  rw [parity_val, parity_val, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_congr rfl fun k hk => by rw [hagree k (Finset.mem_range.1 hk)]] at h
  simp only [Nat.choose_self, Nat.cast_one, one_mul] at h
  exact hpar (add_left_cancel h)

/-! ## Sensitivity -/

private theorem cast_succ_ne (a : ℕ) : ((a + 1 : ℕ) : ZMod 2) ≠ (a : ZMod 2) := by
  push_cast
  intro h
  have := congrArg (· - (a : ZMod 2)) h
  simp at this

/-- Change an entry of {lit}`{0, …, D}` to one of the other parity ({lit}`D ≥ 1`). -/
def flip {D : ℕ} (hD : 1 ≤ D) (v : Fin (D + 1)) : Fin (D + 1) :=
  if h : (v : ℕ) = 0 then ⟨1, by omega⟩ else ⟨v - 1, by omega⟩

theorem flip_parity {D : ℕ} (hD : 1 ≤ D) (v : Fin (D + 1)) :
    ((flip hD v : ℕ) : ZMod 2) ≠ (v : ZMod 2) := by
  unfold flip
  split_ifs with h
  · simp only [h]; exact cast_succ_ne 0
  · have := cast_succ_ne ((v : ℕ) - 1)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this.symm

/-- Flipping the parity of the entry at column {lit}`p + t` changes the orbit at
time {lit}`t`, column {lit}`p`. -/
theorem iterate_ne_of_flip {D : ℕ} (hD : 1 ≤ D) (x : ℕ → Fin (D + 1)) (p t : ℕ) :
    ((gilbreathFin D).global^[t] x) p ≠
      ((gilbreathFin D).global^[t] (Function.update x (p + t) (flip hD (x (p + t))))) p := by
  intro h
  have h' := congrArg Fin.val h
  rw [gilbreathFin_iterate_val, gilbreathFin_iterate_val] at h'
  refine val_ne_of_parity_ne (fun k hk => ?_) ?_ h'
  · simp [Function.update_of_ne (show p + k ≠ p + t by omega)]
  · simpa using (flip_parity hD (x (p + t))).symm

/-- The Gilbreath map on {lit}`{0, …, D}^ℕ`, {lit}`D ≥ 1`, is sensitive (at column 0). -/
theorem gilbreathFin_sensitive {D : ℕ} (hD : 1 ≤ D) : Sensitive (gilbreathFin D).global := by
  refine ⟨1, fun x n => ⟨Function.update x n (flip hD (x n)), fun i hi => ?_, n, fun h => ?_⟩⟩
  · simp [Function.update_of_ne (show i ≠ n by omega)]
  · have := iterate_ne_of_flip hD x 0 n
    simp only [Nat.zero_add] at this
    exact this (h 0 Nat.one_pos)

/-- So it has no equicontinuity points. -/
theorem gilbreathFin_not_isEquicontinuityPoint {D : ℕ} (hD : 1 ≤ D) (x : ℕ → Fin (D + 1)) :
    ¬ IsEquicontinuityPoint (gilbreathFin D).global x :=
  (gilbreathFin_sensitive hD).not_isEquicontinuityPoint x

/-- And no blocking word of any length freezes any column. -/
theorem gilbreathFin_not_isBlocking {D : ℕ} (hD : 1 ≤ D) (w : List (Fin (D + 1))) (p m : ℕ) :
    ¬ IsBlocking (gilbreathFin D).global w p m := by
  rintro ⟨hm, hb⟩
  let x : ℕ → Fin (D + 1) := fun k => w.getD k 0
  let t := w.length
  have hx : ∀ k (hk : k < w.length), x k = w[k] := fun k hk => by
    exact List.getD_eq_getElem _ _ hk
  refine iterate_ne_of_flip hD x p t ?_
  have := hb x trivial (Function.update x (p + t) (flip hD (x (p + t)))) trivial
    (fun k hk => ⟨hx k hk, by
      rw [Function.update_of_ne (show k ≠ p + t by omega)]; exact hx k hk⟩) t 0 hm
  simpa using this

/-- On {lit}`ℕ^ℕ`, where Kůrka's compactness is not available, the map is still sensitive. -/
theorem gilbreath_sensitive : Sensitive step := by
  refine ⟨1, fun x n => ⟨Function.update x n (x n + 1), fun i hi => ?_, n, fun h => ?_⟩⟩
  · simp [Function.update_of_ne (show i ≠ n by omega)]
  · have h0 := h 0 Nat.one_pos
    rw [iterate_step, iterate_step] at h0
    refine val_ne_of_parity_ne (p := 0) (fun k hk => ?_) ?_ h0
    · simp [Function.update_of_ne (show k ≠ n by omega)]
    · simp only [Nat.zero_add, Function.update_self]
      exact (cast_succ_ne (x n)).symm

/-! ## Expansiveness -/

/-- For {lit}`D ≥ 2` the map is not positively expansive: {lit}`1^(m+1) 0 1 0 1 …` and
{lit}`1^(m+1) 2 1 2 1 …` differ, agree on the first {lit}`m + 1` columns, and have the
same image. -/
theorem gilbreathFin_not_positivelyExpansive {D : ℕ} (hD : 2 ≤ D) :
    ¬ PositivelyExpansive (gilbreathFin D).global := by
  rintro ⟨m, hm⟩
  let xs : ℕ → ℕ := fun i => if i ≤ m then 1 else if (i - m) % 2 = 1 then 0 else 1
  let ys : ℕ → ℕ := fun i => if i ≤ m then 1 else if (i - m) % 2 = 1 then 2 else 1
  have hxs : ∀ i, xs i < D + 1 := fun i => by simp only [xs]; split_ifs <;> omega
  have hys : ∀ i, ys i < D + 1 := fun i => by simp only [ys]; split_ifs <;> omega
  let x : ℕ → Fin (D + 1) := fun i => ⟨xs i, hxs i⟩
  let y : ℕ → Fin (D + 1) := fun i => ⟨ys i, hys i⟩
  have hne : x ≠ y := fun h => by
    have := congrArg (fun z => (z (m + 1) : ℕ)) h
    simp [x, y, xs, ys] at this
  have himage : (gilbreathFin D).global x = (gilbreathFin D).global y := by
    funext j
    apply Fin.ext
    rw [gilbreathFin_global_val, gilbreathFin_global_val]
    simp only [x, y, xs, ys, absDiff]
    split_ifs <;> omega
  obtain ⟨t, ht⟩ := hm x y hne
  apply ht
  rcases t with _ | t
  · intro i hi
    apply Fin.ext
    simp [x, y, xs, ys, show i ≤ m by omega]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, himage]
    exact fun _ _ => rfl

/-- For {lit}`D = 1` (rule 102) the map is positively expansive, with window 1. -/
theorem gilbreathFin_one_positivelyExpansive : PositivelyExpansive (gilbreathFin 1).global := by
  refine ⟨1, fun x y hxy => ?_⟩
  have hex : ∃ n, x n ≠ y n := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  classical
  let n := Nat.find hex
  refine ⟨n, fun h => ?_⟩
  have h0 := congrArg Fin.val (h 0 Nat.one_pos)
  rw [gilbreathFin_iterate_val, gilbreathFin_iterate_val] at h0
  refine val_ne_of_parity_ne (p := 0) (fun k hk => ?_) ?_ h0
  · have := Nat.find_min hex (show k < n by simpa using hk)
    push Not at this
    simp [this]
  · have key : ∀ a b : Fin 2, a ≠ b → ((a : ℕ) : ZMod 2) ≠ ((b : ℕ) : ZMod 2) := by decide
    simpa using key _ _ (Nat.find_spec hex)

/-! ## Surjectivity -/

/-- On {lit}`ℕ^ℕ` every row has a row above it. -/
theorem step_surjective : Function.Surjective step := by
  intro y
  refine ⟨fun j => ∑ i ∈ Finset.range j, y i, funext fun j => ?_⟩
  simp only [step, Finset.sum_range_succ, absDiff]
  split_ifs <;> omega

/-- A preimage row for rule 102. -/
def preimageOne (y : ℕ → Fin 2) : ℕ → Fin 2
  | 0 => 0
  | j + 1 => ⟨absDiff (preimageOne y j) (y j), absDiff_lt _ _⟩

/-- On {lit}`{0, 1}^ℕ` the map is surjective. -/
theorem gilbreathFin_one_surjective : Function.Surjective (gilbreathFin 1).global := by
  intro y
  refine ⟨preimageOne y, funext fun j => Fin.ext ?_⟩
  rw [gilbreathFin_global_val]
  show absDiff (preimageOne y j) (absDiff (preimageOne y j) (y j)) = y j
  have h1 := (preimageOne y j).isLt
  have h2 := (y j).isLt
  unfold absDiff
  split_ifs <;> omega

/-- On {lit}`{0, …, D}^ℕ` with {lit}`D ≥ 2` the map is not surjective: a row starting
{lit}`D, 1, D` has no row above it, since the 1 would sit between two entries of
{lit}`{0, D}`. -/
theorem gilbreathFin_not_surjective {D : ℕ} (hD : 2 ≤ D) :
    ¬ Function.Surjective (gilbreathFin D).global := by
  intro hs
  obtain ⟨x, hx⟩ := hs fun i => if i = 1 then ⟨1, by omega⟩ else ⟨D, by omega⟩
  have e0 : ((gilbreathFin D).global x 0 : ℕ) = D := by rw [hx]; simp
  have e1 : ((gilbreathFin D).global x 1 : ℕ) = 1 := by rw [hx]; simp
  have e2 : ((gilbreathFin D).global x 2 : ℕ) = D := by rw [hx]; simp
  rw [gilbreathFin_global_val] at e0 e1 e2
  simp only [Nat.reduceAdd] at e0 e1 e2
  have b0 := (x 0).isLt
  have b1 := (x 1).isLt
  have b2 := (x 2).isLt
  have b3 := (x 3).isLt
  unfold absDiff at e0 e1 e2
  split_ifs at e0 e1 e2 <;> omega

/-! ## The wall as a subshift with a blocking word -/

/-- {lit}`{0, 2}^ℕ ∪ 1·{0, 2}^ℕ`: the head is 0, 1 or 2 and every later entry is 0 or 2. -/
def wallSet : Set (ℕ → ℕ) :=
  {x | (x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2) ∧ ∀ j, 1 ≤ j → x j = 0 ∨ x j = 2}

theorem isClosed_wallSet : IsClosed wallSet := by
  have : wallSet = (fun x : ℕ → ℕ => x 0) ⁻¹' {v | v = 0 ∨ v = 1 ∨ v = 2} ∩
      ⋂ j, (fun x : ℕ → ℕ => x j) ⁻¹' {v | 1 ≤ j → v = 0 ∨ v = 2} := by
    ext x; simp [wallSet]
  rw [this]
  exact ((isClosed_discrete _).preimage (continuous_apply 0)).inter
    (isClosed_iInter fun j => (isClosed_discrete _).preimage (continuous_apply j))

theorem shift_mapsTo_wallSet (g : ℕ) : Set.MapsTo (shift g) wallSet wallSet := by
  rintro x ⟨h0, h⟩
  refine ⟨?_, fun j hj => h (g + j) (by omega)⟩
  rcases g with _ | g
  · simpa using h0
  · simp only [shift_apply, Nat.add_zero]
    rcases h (g + 1) (by omega) with h' | h' <;> simp [h']

/-- The wall subshift. -/
def wallSubshift : Subshift ℕ ℕ := ⟨wallSet, isClosed_wallSet, shift_mapsTo_wallSet⟩

/-- The Gilbreath map sends the wall subshift into itself. -/
theorem step_mapsTo_wallSet : Set.MapsTo step wallSet wallSet := by
  rintro x ⟨h0, h⟩
  have h02 : ∀ a b, (a = 0 ∨ a = 2) → (b = 0 ∨ b = 2) → absDiff a b = 0 ∨ absDiff a b = 2 := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [absDiff]
  rcases h0 with h0 | h0 | h0
  rotate_left
  · have hw := wall_invariant (And.intro h0 h)
    exact ⟨Or.inr (Or.inl hw.1), hw.2⟩
  all_goals
    refine ⟨?_, fun j hj => h02 _ _ (h j hj) (h (j + 1) (by omega))⟩
    rcases h02 (x 0) (x 1) (by omega) (h 1 le_rfl) with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)

/-- On the wall subshift, the word {lit}`1` is blocking at column 0: every orbit
starting with 1 keeps 1 in column 0 forever. The pilot's
{lit}`Tessella.Proofs.Gilbreath.wall_prefix` is the finite-length version. -/
theorem isBlockingOn_wallSet : IsBlockingOn step wallSet [1] 0 1 := by
  refine ⟨Nat.one_pos, fun x hx y hy hw t i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  have hx1 : x 0 = 1 := (hw 0 (by simp)).1
  have hy1 : y 0 = 1 := (hw 0 (by simp)).2
  rw [iterate_step, iterate_step, Nat.add_zero,
    gilbreath_of_wall (r := 0) (And.intro hx1 hx.2) t (Nat.zero_le t),
    gilbreath_of_wall (r := 0) (And.intro hy1 hy.2) t (Nat.zero_le t)]

/-! ## Sensitivity inside the wall subshift

Past the head, points of the wall subshift are twice a {lit}`{0, 1}` sequence, and on those
the map is twice rule 102. Swapping one later 0 and 2 therefore changes column 1 at a later
time, by the parity argument applied to the halves. So the map is sensitive even relative to the
wall subshift, with a window of two columns, and has no equicontinuity points there; the word
{lit}`1` freezes only column 0. -/

/-- Swap 0 and 2. -/
def swap02 (v : ℕ) : ℕ := 2 - v

/-- Swapping a later entry keeps a point in the wall subshift. -/
theorem update_swap02_mem {x : ℕ → ℕ} (hx : x ∈ wallSet) {k : ℕ} (hk : 1 ≤ k) :
    Function.update x k (swap02 (x k)) ∈ wallSet := by
  obtain ⟨h0, h⟩ := hx
  refine ⟨by rwa [Function.update_of_ne (show 0 ≠ k by omega)], fun j hj => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    rw [Function.update_self]
    unfold swap02
    rcases h j hj with e | e <;> rw [e] <;> simp
  · rw [Function.update_of_ne hjk]; exact h j hj

/-- On the wall subshift, column 1 of row {lit}`t` is twice the head of row {lit}`t` over the
halved entries {lit}`x 1 / 2, x 2 / 2, …`. -/
theorem val_one_wall {x : ℕ → ℕ} (hx : x ∈ wallSet) (t : ℕ) :
    val x t 1 = 2 * val (fun j => x (j + 1) / 2) t 0 := by
  rw [← Tessella.Proofs.GilbreathTowers.val_shift, ← Tessella.Proofs.GilbreathTowers.val_double]
  congr 2
  funext j
  rcases hx.2 (j + 1) (by omega) with e | e <;> rw [e]

/-- The Gilbreath map is sensitive relative to the wall subshift, with the window of
columns 0 and 1. -/
theorem step_sensitiveOn_wallSet : SensitiveOn step wallSet := by
  refine ⟨2, fun x hx n => ?_⟩
  set y := Function.update x (n + 1) (swap02 (x (n + 1)))
  have hy : y ∈ wallSet := update_swap02_mem hx (by omega)
  refine ⟨y, hy, fun i hi => ?_, n, fun h => ?_⟩
  · simp [y, Function.update_of_ne (show i ≠ n + 1 by omega)]
  · have h1 := h 1 (by omega)
    rw [iterate_step, iterate_step, val_one_wall hx, val_one_wall hy] at h1
    refine val_ne_of_parity_ne (x := fun j => x (j + 1) / 2) (y := fun j => y (j + 1) / 2)
      (t := n) (p := 0) (fun k hk => ?_) ?_ (by omega)
    · simp [y, Function.update_of_ne (show k + 1 ≠ n + 1 by omega)]
    · simp only [Nat.zero_add, y, Function.update_self, swap02]
      rcases hx.2 (n + 1) (by omega) with e | e <;> rw [e] <;> decide

/-- So the map has no equicontinuity points relative to the wall subshift. -/
theorem step_not_isEquicontinuityPointOn_wallSet {x : ℕ → ℕ} (hx : x ∈ wallSet) :
    ¬ IsEquicontinuityPointOn step wallSet x :=
  step_sensitiveOn_wallSet.not_isEquicontinuityPointOn hx

end Tessella.Dynamics.Gilbreath
