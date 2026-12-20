module

public import Tessella.Proofs.Core.Gilbreath
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The image of the Gilbreath map

A word {lit}`w` appears in the image of the Gilbreath map on {lit}`{0, …, D}^ℕ` when some
sequence with entries at most {lit}`D` has image starting with {lit}`w`
({lit}`hasPreimage_iff_prefix`). Whether it does is decided by a finite automaton whose states
are the sets of possible current entries ({lit}`stepSet`, {lit}`ends`): start with all of
{lit}`{0, …, D}`, and on letter {lit}`a` move to the values at distance {lit}`a` from the
current set. The word is in the image exactly when the set never becomes empty
({lit}`hasPreimage_iff_ends`).

For {lit}`D = 2` the reachable nonempty states are {lit}`{0, 1, 2}`, {lit}`{0, 2}` and
{lit}`{1}`, and counting words through them gives the closed form
{lit}`imageCount 2 n = F (2n + 3) - 2^n` with {lit}`F` the Fibonacci numbers
({lit}`imageCount_two`). So the image has entropy {lit}`2 log φ = log φ²`
({lit}`tendsto_log_imageCount_two`), less than the full shift's {lit}`log 3`.

For {lit}`D = 3` the states are {lit}`{0, 1, 2, 3}`, {lit}`{0, 3}` and {lit}`{1, 2}`, and
{lit}`3 * imageCount 3 n = (2 + √3)^(n+1) + (2 - √3)^(n+1) - 2^n`
({lit}`imageCount_three_real`), so the entropy is {lit}`log (2 + √3)`
({lit}`tendsto_log_imageCount_three`), less than {lit}`log 4`.
-/

@[expose] public section

namespace Tessella.Dynamics.GilbreathImage

open Finset Tessella.Exact.Gilbreath

/-! ## Preimages -/

/-- {lit}`w` lifts from {lit}`x`: there are {lit}`x = x₀, x₁, …, x_n` with entries after
{lit}`x₀` at most {lit}`D` and {lit}`|x_i - x_(i+1)| = w_i`. -/
def Lifts (D : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | x, a :: w => ∃ y ≤ D, absDiff x y = a ∧ Lifts D y w

/-- {lit}`w` has a preimage word with entries at most {lit}`D`. -/
def HasPreimage (D : ℕ) (w : List ℕ) : Prop := ∃ x ≤ D, Lifts D x w

/-- The image words are the prefixes of images of bounded sequences. -/
theorem hasPreimage_iff_prefix (D : ℕ) (w : List ℕ) :
    HasPreimage D w ↔
      ∃ x : ℕ → ℕ, (∀ j, x j ≤ D) ∧ ∀ i (h : i < w.length), step x i = w[i] := by
  -- `Lifts` from `x₀` is a bounded sequence starting at `x₀` with that prefix
  have key : ∀ w : List ℕ, ∀ x₀ ≤ D, Lifts D x₀ w ↔
      ∃ x : ℕ → ℕ, x 0 = x₀ ∧ (∀ j, x j ≤ D) ∧ ∀ i (h : i < w.length), step x i = w[i] := by
    intro w
    induction w with
    | nil =>
      intro x₀ hx₀
      exact ⟨fun _ => ⟨fun _ => x₀, rfl, fun _ => hx₀, fun i h => absurd h (by simp)⟩,
        fun _ => trivial⟩
    | cons a w ih =>
      intro x₀ hx₀
      constructor
      · rintro ⟨y, hy, hxy, hl⟩
        obtain ⟨z, hz0, hzD, hz⟩ := (ih y hy).1 hl
        refine ⟨fun j => Nat.casesOn j x₀ z, rfl, fun j => ?_, fun i h => ?_⟩
        · cases j with
          | zero => exact hx₀
          | succ j => exact hzD j
        · cases i with
          | zero => simp [step, hz0, hxy]
          | succ i =>
            have := hz i (by simp at h; omega)
            simpa [step] using this
      · rintro ⟨x, hx0, hxD, hx⟩
        refine ⟨x 1, hxD 1, ?_, (ih (x 1) (hxD 1)).2 ⟨fun j => x (j + 1), rfl,
          fun j => hxD (j + 1), fun i h => ?_⟩⟩
        · have := hx 0 (by simp)
          simpa [step, hx0] using this
        · have := hx (i + 1) (by simp; omega)
          simpa [step] using this
  constructor
  · rintro ⟨x₀, hx₀, hl⟩
    obtain ⟨x, -, hxD, hx⟩ := (key w x₀ hx₀).1 hl
    exact ⟨x, hxD, hx⟩
  · rintro ⟨x, hxD, hx⟩
    exact ⟨x 0, hxD 0, (key w (x 0) (hxD 0)).2 ⟨x, rfl, hxD, hx⟩⟩

/-! ## The subset automaton -/

/-- The values at most {lit}`D` at distance {lit}`a` from some element of {lit}`S`. -/
def stepSet (D : ℕ) (S : Finset ℕ) (a : ℕ) : Finset ℕ :=
  (range (D + 1)).filter fun y => ∃ x ∈ S, absDiff x y = a

/-- The possible last entries of a preimage of {lit}`w` starting in {lit}`S`. -/
def ends (D : ℕ) : Finset ℕ → List ℕ → Finset ℕ
  | S, [] => S
  | S, a :: w => ends D (stepSet D S a) w

theorem ends_nonempty_iff (D : ℕ) (w : List ℕ) :
    ∀ S : Finset ℕ, (ends D S w).Nonempty ↔ ∃ x ∈ S, Lifts D x w := by
  induction w with
  | nil => intro S; simp [ends, Lifts, Finset.Nonempty]
  | cons a w ih =>
    intro S
    rw [ends, ih]
    simp only [stepSet, mem_filter, mem_range, Lifts]
    constructor
    · rintro ⟨y, ⟨hy, x, hx, hxy⟩, hl⟩
      exact ⟨x, hx, y, by omega, hxy, hl⟩
    · rintro ⟨x, hx, y, hy, hxy, hl⟩
      exact ⟨y, ⟨by omega, x, hx, hxy⟩, hl⟩

/-- A word is in the image exactly when the automaton never reaches the empty set. -/
theorem hasPreimage_iff_ends (D : ℕ) (w : List ℕ) :
    HasPreimage D w ↔ (ends D (range (D + 1)) w).Nonempty := by
  rw [ends_nonempty_iff]
  simp only [HasPreimage, mem_range]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, by omega, h⟩, fun ⟨x, hx, h⟩ => ⟨x, by omega, h⟩⟩

/-- Membership in the image is decided by the automaton. -/
instance (D : ℕ) : DecidablePred (HasPreimage D) :=
  fun w => decidable_of_iff _ (hasPreimage_iff_ends D w).symm

theorem ends_empty (D : ℕ) (w : List ℕ) : ends D ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [ends, show stepSet D ∅ a = ∅ by simp [stepSet], ih]

/-! ## Counting image words -/

/-- The words of length {lit}`n` with letters at most {lit}`D`. -/
def words (D : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (range (D + 1)).biUnion fun a => (words D n).image (List.cons a)

/-- The number of words of length {lit}`n` that occur in the image. -/
def imageCount (D n : ℕ) : ℕ := ((words D n).filter (HasPreimage D)).card

/-- The number of words of length {lit}`n` read from state {lit}`S` without reaching the
empty set. -/
def stateCount (D : ℕ) (S : Finset ℕ) (n : ℕ) : ℕ :=
  ((words D n).filter fun w => (ends D S w).Nonempty).card

theorem imageCount_eq (D n : ℕ) : imageCount D n = stateCount D (range (D + 1)) n := by
  unfold imageCount stateCount
  congr 1

theorem stateCount_zero (D : ℕ) (S : Finset ℕ) :
    stateCount D S 0 = if S.Nonempty then 1 else 0 := by
  unfold stateCount words
  split_ifs with h
  · simp [ends, Finset.filter_singleton, h]
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [ends, Finset.filter_singleton, h]

/-- Reading the first letter. -/
theorem stateCount_succ (D : ℕ) (S : Finset ℕ) (n : ℕ) :
    stateCount D S (n + 1) = ∑ a ∈ range (D + 1), stateCount D (stepSet D S a) n := by
  classical
  unfold stateCount
  rw [words, Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.filter_image, Finset.card_image_of_injective _ List.cons_injective]
    rfl
  · intro a _ b _ hab
    simp only [Function.onFun]
    refine Finset.disjoint_left.2 fun w ha hb => ?_
    simp only [mem_filter, mem_image] at ha hb
    obtain ⟨⟨u, -, rfl⟩, -⟩ := ha
    obtain ⟨⟨v, -, hv⟩, -⟩ := hb
    exact hab (List.cons_eq_cons.1 hv).1.symm

theorem stateCount_empty (D n : ℕ) : stateCount D ∅ n = 0 := by
  simp [stateCount, ends_empty]

/-! ## The case {lit}`D = 2` -/

theorem stepSet_two :
    stepSet 2 {0, 1, 2} 0 = {0, 1, 2} ∧ stepSet 2 {0, 1, 2} 1 = {0, 1, 2} ∧
    stepSet 2 {0, 1, 2} 2 = {0, 2} ∧
    stepSet 2 {0, 2} 0 = {0, 2} ∧ stepSet 2 {0, 2} 1 = {1} ∧ stepSet 2 {0, 2} 2 = {0, 2} ∧
    stepSet 2 {1} 0 = {1} ∧ stepSet 2 {1} 1 = {0, 2} ∧ stepSet 2 {1} 2 = ∅ := by
  decide

/-- The counts from the three states are Fibonacci numbers, and from the start state
{lit}`F (2n + 3) - 2^n`. -/
theorem stateCount_two (n : ℕ) :
    stateCount 2 {0, 1, 2} n + 2 ^ n = Nat.fib (2 * n + 3) ∧
    stateCount 2 {0, 2} n = Nat.fib (2 * n + 2) ∧
    stateCount 2 {1} n = Nat.fib (2 * n + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := stepSet_two
  induction n with
  | zero => simp [stateCount_zero, Nat.fib_add_two]
  | succ n ih =>
    obtain ⟨iA, iB, iC⟩ := ih
    simp only [stateCount_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, stateCount_empty]
    have f1 : Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, Nat.fib_add_two]; ring
    have f2 : Nat.fib (2 * (n + 1) + 2) = Nat.fib (2 * n + 1 + 2) + Nat.fib (2 * n + 2) := by
      rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 2 by ring, Nat.fib_add_two]; ring
    have f3 : Nat.fib (2 * n + 1 + 2) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) :=
      Nat.fib_add_two
    have f4 : Nat.fib (2 * (n + 1) + 3) = Nat.fib (2 * n + 2 + 2) + Nat.fib (2 * n + 3) := by
      rw [show 2 * (n + 1) + 3 = 2 * n + 3 + 2 by ring, Nat.fib_add_two]
      rw [show 2 * n + 3 + 1 = 2 * n + 2 + 2 by ring]; ring
    have f5 : Nat.fib (2 * n + 2 + 2) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := by
      rw [Nat.fib_add_two]
    have f6 : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1 + 2) := by ring_nf
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ]; omega
    · omega
    · omega

/-- The number of image words of length {lit}`n` for {lit}`D = 2`. -/
theorem imageCount_two (n : ℕ) : imageCount 2 n = Nat.fib (2 * n + 3) - 2 ^ n := by
  rw [imageCount_eq, show range (2 + 1) = ({0, 1, 2} : Finset ℕ) by decide]
  have := (stateCount_two n).1
  omega

/-- A brute-force check of the closed forms: 26 of the 27 words of length 3 over
{lit}`{0, 1, 2}` are image words (the orphan is {lit}`2, 1, 2`), and 62 of the 64 over
{lit}`{0, 1, 2, 3}`. -/
example : imageCount 2 3 = 26 ∧ imageCount 3 3 = 62 := by decide +kernel

/-! ## Entropy for {lit}`D = 2` -/

open Real Filter Topology
open scoped goldenRatio

/-- {lit}`φ^n ≤ F (n + 2)`. -/
theorem goldenRatio_pow_le_fib (n : ℕ) : φ ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  have key : ∀ n, φ ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧ φ ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
    intro n
    induction n with
    | zero =>
      norm_num [Nat.fib_add_two]
      exact goldenRatio_lt_two.le
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hf : (Nat.fib (n + 1 + 3) : ℝ) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
        rw [show n + 1 + 3 = (n + 2) + 2 by ring, Nat.fib_add_two]; push_cast; ring_nf
      have hp := goldenRatio_pow_sub_goldenRatio_pow n
      rw [hf, show n + 1 + 1 = n + 2 by ring]
      linarith [ih.1, ih.2]
  exact (key n).1

/-- {lit}`F (n + 1) ≤ φ^n`. -/
theorem fib_le_goldenRatio_pow (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ φ ^ n := by
  have key : ∀ n, (Nat.fib (n + 1) : ℝ) ≤ φ ^ n ∧ (Nat.fib (n + 2) : ℝ) ≤ φ ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num [Nat.fib_add_two]; exact one_lt_goldenRatio.le
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hf : (Nat.fib (n + 1 + 2) : ℝ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
        rw [Nat.fib_add_two]; push_cast; ring_nf
      have hp := goldenRatio_pow_sub_goldenRatio_pow n
      rw [hf, show n + 1 + 1 = n + 2 by ring]
      linarith [ih.1, ih.2]
  exact (key n).1

/-- {lit}`2^n ≤ F (2n + 2)`. -/
theorem two_pow_le_fib (n : ℕ) : 2 ^ n ≤ Nat.fib (2 * n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Nat.fib (2 * (n + 1) + 2) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := by
      rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, Nat.fib_add_two]
    have h2 : Nat.fib (2 * n + 2) ≤ Nat.fib (2 * n + 3) := Nat.fib_mono (by omega)
    rw [pow_succ, h1]; omega

/-- The count lies between {lit}`F (2n + 1)` and {lit}`F (2n + 3)`. -/
theorem imageCount_two_bounds (n : ℕ) :
    Nat.fib (2 * n + 1) ≤ imageCount 2 n ∧ imageCount 2 n ≤ Nat.fib (2 * n + 3) := by
  rw [imageCount_two]
  have h1 := two_pow_le_fib n
  have h2 : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
    rw [show 2 * n + 3 = (2 * n + 1) + 2 by ring, Nat.fib_add_two]
  generalize 2 ^ n = p at *
  omega

/-- The entropy of the image for {lit}`D = 2`: {lit}`log (imageCount 2 n) / n → 2 log φ`. -/
theorem tendsto_log_imageCount_two :
    Tendsto (fun n : ℕ => Real.log (imageCount 2 n) / n) atTop (𝓝 (2 * Real.log φ)) := by
  set l := Real.log φ
  have hl : 0 < l := Real.log_pos one_lt_goldenRatio
  have hlow : ∀ n : ℕ, 1 ≤ n → 2 * l - l / n ≤ Real.log (imageCount 2 n) / n := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hc : φ ^ (2 * k + 1) ≤ (imageCount 2 (k + 1) : ℝ) := by
      have h1 := goldenRatio_pow_le_fib (2 * k + 1)
      have h2 := (imageCount_two_bounds (k + 1)).1
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring] at h2
      exact h1.trans (by exact_mod_cast h2)
    have hlog : (2 * k + 1 : ℝ) * l ≤ Real.log (imageCount 2 (k + 1)) := by
      have := Real.log_le_log (pow_pos goldenRatio_pos _) hc
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hn' : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    rw [show 2 * l - l / ((k + 1 : ℕ) : ℝ) = (2 * k + 1 : ℝ) * l / ((k + 1 : ℕ) : ℝ) by
      field_simp; push_cast; ring]
    exact div_le_div_of_nonneg_right hlog hn'.le
  have hup : ∀ n : ℕ, 1 ≤ n → Real.log (imageCount 2 n) / n ≤ 2 * l + 2 * l / n := by
    intro n hn
    have hc : (imageCount 2 n : ℝ) ≤ φ ^ (2 * n + 2) := by
      have h1 := fib_le_goldenRatio_pow (2 * n + 2)
      have h2 := (imageCount_two_bounds n).2
      exact (by exact_mod_cast h2 : (imageCount 2 n : ℝ) ≤ Nat.fib (2 * n + 3)).trans h1
    have hpos : (0 : ℝ) < imageCount 2 n := by
      have h2 := (imageCount_two_bounds n).1
      have : 1 ≤ Nat.fib (2 * n + 1) := Nat.fib_pos.2 (by omega)
      exact_mod_cast (by omega : 0 < imageCount 2 n)
    have hlog : Real.log (imageCount 2 n) ≤ (2 * n + 2 : ℝ) * l := by
      have := Real.log_le_log hpos hc
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show 2 * l + 2 * l / (n : ℝ) = (2 * n + 2 : ℝ) * l / n by field_simp]
    exact div_le_div_of_nonneg_right hlog hn'.le
  have hlim0 : Tendsto (fun n : ℕ => l / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat l
  have hlim0' : Tendsto (fun n : ℕ => 2 * l / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (2 * l)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => 2 * l - l / n)
    (h := fun n : ℕ => 2 * l + 2 * l / n) ?_ ?_ ?_ ?_
  · simpa using tendsto_const_nhds.sub hlim0
  · simpa using tendsto_const_nhds.add hlim0'
  · exact eventually_atTop.2 ⟨1, hlow⟩
  · exact eventually_atTop.2 ⟨1, hup⟩

/-! ## The case {lit}`D = 3`

The reachable nonempty states are {lit}`{0, 1, 2, 3}`, {lit}`{0, 3}` and {lit}`{1, 2}`. The
counts are expressed through {lit}`U 0 = 0`, {lit}`U 1 = 1`, {lit}`U (k + 2) = 4 U (k + 1) - U k`,
whose characteristic roots are {lit}`2 ± √3`. -/

/-- {lit}`U 0 = 0`, {lit}`U 1 = 1`, {lit}`U (k + 2) = 4 U (k + 1) - U k`. -/
def U : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => 4 * U (k + 1) - U k

theorem U_succ_succ (k : ℕ) : U (k + 2) = 4 * U (k + 1) - U k := rfl

theorem stepSet_three :
    stepSet 3 {0, 1, 2, 3} 0 = {0, 1, 2, 3} ∧ stepSet 3 {0, 1, 2, 3} 1 = {0, 1, 2, 3} ∧
    stepSet 3 {0, 1, 2, 3} 2 = {0, 1, 2, 3} ∧ stepSet 3 {0, 1, 2, 3} 3 = {0, 3} ∧
    stepSet 3 {0, 3} 0 = {0, 3} ∧ stepSet 3 {0, 3} 1 = {1, 2} ∧
    stepSet 3 {0, 3} 2 = {1, 2} ∧ stepSet 3 {0, 3} 3 = {0, 3} ∧
    stepSet 3 {1, 2} 0 = {1, 2} ∧ stepSet 3 {1, 2} 1 = {0, 1, 2, 3} ∧
    stepSet 3 {1, 2} 2 = {0, 3} ∧ stepSet 3 {1, 2} 3 = ∅ := by
  decide

/-- The counts from the three states for {lit}`D = 3`. -/
theorem stateCount_three (n : ℕ) :
    3 * (stateCount 3 {0, 1, 2, 3} n : ℤ) + 2 ^ n = 2 * (U (n + 2) - 2 * U (n + 1)) ∧
    3 * (stateCount 3 {0, 3} n : ℤ) = 2 ^ n + 2 * (U (n + 1) + U n) ∧
    (stateCount 3 {1, 2} n : ℤ) = U (n + 1) - U n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := stepSet_three
  induction n with
  | zero => simp [stateCount_zero, U]
  | succ n ih =>
    obtain ⟨iA, iB, iC⟩ := ih
    simp only [stateCount_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, stateCount_empty]
    have r1 := U_succ_succ n
    have r2 := U_succ_succ (n + 1)
    push_cast
    rw [pow_succ]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The number of image words of length {lit}`n` for {lit}`D = 3`:
{lit}`3 * imageCount 3 n + 2^n = 2 (U (n + 2) - 2 U (n + 1))`. -/
theorem imageCount_three (n : ℕ) :
    3 * (imageCount 3 n : ℤ) + 2 ^ n = 2 * (U (n + 2) - 2 * U (n + 1)) := by
  rw [imageCount_eq, show range (3 + 1) = ({0, 1, 2, 3} : Finset ℕ) by decide]
  exact (stateCount_three n).1

/-- Binet's formula for {lit}`U`, with {lit}`r = 2 + √3` and {lit}`s = 2 - √3`. -/
theorem U_binet (k : ℕ) :
    (U k : ℝ) * (2 * √3) = (2 + √3) ^ k - (2 - √3) ^ k := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : ∀ k, (U k : ℝ) * (2 * √3) = (2 + √3) ^ k - (2 - √3) ^ k ∧
      (U (k + 1) : ℝ) * (2 * √3) = (2 + √3) ^ (k + 1) - (2 - √3) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [U]; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 by ring, U_succ_succ]
      push_cast
      have e1 : (2 + √3) ^ (k + 2) = 4 * (2 + √3) ^ (k + 1) - (2 + √3) ^ k := by
        rw [pow_succ, pow_succ]; linear_combination (2 + √3) ^ k * h3
      have e2 : (2 - √3) ^ (k + 2) = 4 * (2 - √3) ^ (k + 1) - (2 - √3) ^ k := by
        rw [pow_succ, pow_succ]; linear_combination (2 - √3) ^ k * h3
      rw [e1, e2]
      linear_combination 4 * ih.2 - ih.1
  exact (key k).1

/-- The count in closed form: {lit}`3 * imageCount 3 n = r^(n+1) + s^(n+1) - 2^n`. -/
theorem imageCount_three_real (n : ℕ) :
    3 * (imageCount 3 n : ℝ) = (2 + √3) ^ (n + 1) + (2 - √3) ^ (n + 1) - 2 ^ n := by
  have hc := imageCount_three n
  have hc' : 3 * (imageCount 3 n : ℝ) + 2 ^ n = 2 * ((U (n + 2) : ℝ) - 2 * U (n + 1)) := by
    exact_mod_cast hc
  have b1 := U_binet (n + 1)
  have b2 := U_binet (n + 2)
  -- multiply through by `2 √3`
  have hmul : (3 * (imageCount 3 n : ℝ) + 2 ^ n) * (2 * √3) =
      ((2 + √3) ^ (n + 1) + (2 - √3) ^ (n + 1)) * (2 * √3) := by
    rw [hc']
    have e1 : (2 + √3) ^ (n + 2) = (2 + √3) ^ (n + 1) * (2 + √3) := pow_succ _ _
    have e2 : (2 - √3) ^ (n + 2) = (2 - √3) ^ (n + 1) * (2 - √3) := pow_succ _ _
    linear_combination 2 * b2 - 4 * b1 + 2 * e1 - 2 * e2
  have hne : (2 * √3 : ℝ) ≠ 0 := by positivity
  have := mul_right_cancel₀ hne hmul
  linarith

/-- The entropy of the image for {lit}`D = 3`: {lit}`log (imageCount 3 n) / n → log (2 + √3)`. -/
theorem tendsto_log_imageCount_three :
    Tendsto (fun n : ℕ => Real.log (imageCount 3 n) / n) atTop (𝓝 (Real.log (2 + √3))) := by
  set r : ℝ := 2 + √3
  set l := Real.log r
  have hs3 : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hr2 : (2 : ℝ) ≤ r := by simp only [r]; linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hspow : ∀ k : ℕ, 0 ≤ (2 - √3 : ℝ) ^ k ∧ (2 - √3 : ℝ) ^ k ≤ 1 := fun k =>
    ⟨pow_nonneg (by linarith) k, pow_le_one₀ (by linarith) (by linarith)⟩
  have hrpow : ∀ k : ℕ, 1 ≤ r ^ k := fun k => one_le_pow₀ (by linarith)
  have h2pow : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) ≤ r ^ (n + 1) := fun n =>
    pow_le_pow_left₀ (by norm_num) hr2 _
  -- `r^(n+1) / 6 ≤ count ≤ r^(n+1)`
  have hlow' : ∀ n : ℕ, r ^ (n + 1) / 6 ≤ (imageCount 3 n : ℝ) := by
    intro n
    have hc := imageCount_three_real n
    have := (hspow (n + 1)).1
    have := h2pow n
    rw [pow_succ 2 n] at this
    linarith
  have hup' : ∀ n : ℕ, (imageCount 3 n : ℝ) ≤ r ^ (n + 1) := by
    intro n
    have hc := imageCount_three_real n
    have := (hspow (n + 1)).2
    have := hrpow (n + 1)
    have : (0 : ℝ) < 2 ^ n := by positivity
    linarith
  have hpos : ∀ n : ℕ, (0 : ℝ) < imageCount 3 n := fun n =>
    lt_of_lt_of_le (by have := hrpow (n + 1); positivity) (hlow' n)
  have hlow : ∀ n : ℕ, 1 ≤ n → l + (l - Real.log 6) / n ≤ Real.log (imageCount 3 n) / n := by
    intro n hn
    have hlog : (n + 1 : ℝ) * l - Real.log 6 ≤ Real.log (imageCount 3 n) := by
      have := Real.log_le_log (by have := hrpow (n + 1); positivity) (hlow' n)
      rw [Real.log_div (by have := hrpow (n + 1); positivity) (by norm_num), Real.log_pow] at this
      push_cast at this; linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show l + (l - Real.log 6) / (n : ℝ) = ((n + 1 : ℝ) * l - Real.log 6) / n by
      field_simp; ring]
    exact div_le_div_of_nonneg_right hlog hn'.le
  have hup : ∀ n : ℕ, 1 ≤ n → Real.log (imageCount 3 n) / n ≤ l + l / n := by
    intro n hn
    have hlog : Real.log (imageCount 3 n) ≤ (n + 1 : ℝ) * l := by
      have := Real.log_le_log (hpos n) (hup' n)
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show l + l / (n : ℝ) = (n + 1 : ℝ) * l / n by field_simp]
    exact div_le_div_of_nonneg_right hlog hn'.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => l + (l - Real.log 6) / n)
    (h := fun n : ℕ => l + l / n) ?_ ?_ ?_ ?_
  · simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (l - Real.log 6))
  · simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat l)
  · exact eventually_atTop.2 ⟨1, hlow⟩
  · exact eventually_atTop.2 ⟨1, hup⟩

end Tessella.Dynamics.GilbreathImage
