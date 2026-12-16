module

public import Tessella.Exact.Tilings.AmmannBeenker.Window
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Init.Data.Range.Lemmas

/-! Correctness of the exact quadratic window comparisons. -/

public section

namespace Tessella.Exact.AmmannBeenkerWindow

theorem nonnegSqrt2_iff (a b : ℤ) :
    nonnegSqrt2 a b = true ↔ 0 ≤ (a : ℝ) + b * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  simp only [nonnegSqrt2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((⟨ha, hb⟩ | ⟨ha, h⟩) | ⟨hb, h⟩)
    · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
      have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
      positivity
    · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
      have h' : (2 : ℝ) * b * b ≤ a * a := by exact_mod_cast h
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hpos hpos, mul_self_nonneg ((a : ℝ) - b * Real.sqrt 2)]
    · have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
      have h' : (a : ℝ) * a ≤ 2 * b * b := by exact_mod_cast h
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hpos hpos, mul_nonneg hb' hpos.le]
  · intro h
    by_cases ha : 0 ≤ a
    · by_cases hb : 0 ≤ b
      · exact Or.inl (Or.inl ⟨ha, hb⟩)
      · refine Or.inl (Or.inr ⟨ha, ?_⟩)
        have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
        have hb' : (b : ℝ) < 0 := by exact_mod_cast not_le.mp hb
        have hle : -(b : ℝ) * Real.sqrt 2 ≤ a := by linarith
        have h0 : 0 ≤ -(b : ℝ) * Real.sqrt 2 := mul_nonneg (by linarith) hpos.le
        have hsq := mul_self_le_mul_self h0 hle
        have : (2 : ℝ) * b * b ≤ a * a := by nlinarith
        exact_mod_cast this
    · have ha' : (a : ℝ) < 0 := by exact_mod_cast not_le.mp ha
      have hb' : (0 : ℝ) ≤ b := by
        by_contra hb
        push Not at hb
        nlinarith [mul_pos hpos hpos]
      refine Or.inr ⟨by exact_mod_cast hb', ?_⟩
      have : (a : ℝ) * a ≤ 2 * b * b := by nlinarith [mul_pos hpos hpos]
      exact_mod_cast this

theorem sqrt2_eq_zero_iff (a b : ℤ) :
    (a : ℝ) + b * Real.sqrt 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · subst hb
      simp at h
      exact ⟨h, rfl⟩
    · exfalso
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      have : Real.sqrt 2 = ((-a / b : ℚ) : ℝ) := by
        push_cast
        field_simp
        linarith
      exact irrational_sqrt_two.ne_rat _ this
  · rintro ⟨rfl, rfl⟩
    simp

theorem floorDivSqrt2_spec (a : ℤ) :
    ((floorDivSqrt2 a : ℤ) : ℝ) ≤ (a : ℝ) / Real.sqrt 2 ∧
      (a : ℝ) / Real.sqrt 2 < ((floorDivSqrt2 a : ℤ) : ℝ) + 1 := by
  let n := a.natAbs
  let r := Nat.sqrt (n * n / 2)
  have hlo := Nat.sqrt_le (n * n / 2)
  have hhi := Nat.lt_succ_sqrt (n * n / 2)
  change r * r ≤ n * n / 2 at hlo
  change n * n / 2 < (r + 1) * (r + 1) at hhi
  have hlo' : 2 * (r * r) ≤ n * n := by omega
  have hhi' : n * n < 2 * ((r + 1) * (r + 1)) := by omega
  have hloR : (2 : ℝ) * (r : ℝ) * r ≤ (n : ℝ) * n := by
    have h : (2 : ℝ) * ((r : ℝ) * r) ≤ (n : ℝ) * n := by exact_mod_cast hlo'
    simpa [mul_assoc] using h
  have hhiR : (n : ℝ) * n < (2 : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 1) := by
    have h : (n : ℝ) * n < (2 : ℝ) * (((r : ℝ) + 1) * ((r : ℝ) + 1)) := by
      exact_mod_cast hhi'
    simpa [mul_assoc] using h
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  let t : ℝ := (n : ℝ) / Real.sqrt 2
  have ht : 0 ≤ t := div_nonneg (by positivity) hp.le
  have htSq : t * t = (n : ℝ) * n / 2 := by
    dsimp [t]
    field_simp
    nlinarith
  have hlow : (r : ℝ) ≤ t := by nlinarith [sq_nonneg ((r : ℝ) + t)]
  have hhigh : t < (r : ℝ) + 1 := by nlinarith [sq_nonneg ((r : ℝ) + 1 + t)]
  have hcast : (n : ℝ) = |(a : ℝ)| := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs a)
    simpa only [Int.cast_natCast, Int.cast_abs, n] using h
  by_cases ha : 0 ≤ a
  · have hae : (a : ℝ) = n := by
      rw [abs_of_nonneg (by exact_mod_cast ha)] at hcast
      linarith
    simp only [floorDivSqrt2, ite_eq_right (not_lt.mpr ha)]
    change (r : ℝ) ≤ (a : ℝ) / Real.sqrt 2 ∧
      (a : ℝ) / Real.sqrt 2 < (r : ℝ) + 1
    simpa [hae, t] using And.intro hlow hhigh
  · have ha' : a < 0 := lt_of_not_ge ha
    have hae : (a : ℝ) = -(n : ℝ) := by
      rw [abs_of_neg (by exact_mod_cast ha')] at hcast
      linarith
    have hne : (r : ℝ) ≠ t := by
      intro heq
      have hzero : ((2 * (r : ℤ) : ℤ) : ℝ) +
          ((-(n : ℤ) : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
        push_cast
        dsimp [t] at heq
        field_simp at heq
        nlinarith
      have hn := (sqrt2_eq_zero_iff (2 * (r : ℤ)) (-(n : ℤ))).mp hzero
      have : n = 0 := by exact_mod_cast (neg_eq_zero.mp hn.2)
      simp [n, Int.natAbs_eq_zero] at this
      omega
    have hlow' : (r : ℝ) < t := lt_of_le_of_ne hlow hne
    simp only [floorDivSqrt2, ite_eq_left ha', Int.cast_sub, Int.cast_neg, Int.cast_one]
    change (-(r : ℝ) - 1) ≤ (a : ℝ) / Real.sqrt 2 ∧
      (a : ℝ) / Real.sqrt 2 < (-(r : ℝ) - 1) + 1
    rw [hae, neg_div]
    dsimp [t] at hlow' hhigh
    constructor <;> linarith

theorem positiveWithTie_iff (margin : Q2) (tiePositive : Bool)
    (hn : (margin.a : ℝ) + margin.b * Real.sqrt 2 ≠ 0) :
    positiveWithTie margin tiePositive = true ↔
      0 < (margin.a : ℝ) + margin.b * Real.sqrt 2 := by
  have hcoeff : ¬ (margin.a = 0 ∧ margin.b = 0) := by
    intro h
    exact hn ((sqrt2_eq_zero_iff margin.a margin.b).mpr h)
  simp only [positiveWithTie, Bool.and_eq_true, beq_iff_eq, hcoeff, ↓reduceIte,
    nonnegSqrt2_iff]
  exact le_iff_lt_or_eq.trans (or_iff_left hn.symm)

theorem positiveWithTie_nonneg (m : Q2) (tie : Bool) (h : positiveWithTie m tie = true) :
    0 ≤ (m.a : ℝ) + m.b * Real.sqrt 2 := by
  unfold positiveWithTie at h
  split at h
  · rename_i hz
    simp only [Bool.and_eq_true, beq_iff_eq] at hz
    simp [hz.1, hz.2]
  · exact (nonnegSqrt2_iff m.a m.b).mp h

/-- Every accepted hidden point lies in the displayed strict bounding box. -/
theorem accepted_hidden_bounds (n shift : Zeta8) (ha : accepted n shift = true) :
    let m := shifted n shift
    let x := (m.c0 : ℝ) + ((m.c3 : ℝ) - m.c1) * Real.sqrt 2 / 2
    let y := -(m.c2 : ℝ) + ((m.c1 : ℝ) + m.c3) * Real.sqrt 2 / 2
    (-10000 : ℝ) < x ∧ x < 20000 ∧ -10000 ≤ y ∧ y < 20000 := by
  dsimp only
  simp only [accepted, Bool.and_eq_true] at ha
  have hy0 := positiveWithTie_nonneg _ _ ha.1.1.1.1.1.1.1
  have hy1 := positiveWithTie_nonneg _ _ ha.1.1.1.1.1.1.2
  have hx0 := positiveWithTie_nonneg _ _ ha.1.1.1.2
  have hx1 := positiveWithTie_nonneg _ _ ha.1.1.2
  dsimp at hx0 hx1 hy0 hy1
  push_cast at hx0 hx1 hy0 hy1
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  have hu : Real.sqrt 2 < 2 := by nlinarith
  constructor
  · nlinarith only [hx0, hu]
  constructor
  · nlinarith only [hx1, hu]
  constructor
  · nlinarith only [hy0]
  · nlinarith only [hy1, hu]

private theorem floor_shift_bounds (a s : ℤ) :
    let q := (floorDivSqrt2 a - s) / 10000
    (q : ℝ) ≤ ((a : ℝ) / Real.sqrt 2 - s) / 10000 ∧
      ((a : ℝ) / Real.sqrt 2 - s) / 10000 < (q : ℝ) + 1 := by
  have heq : ⌊(a : ℝ) / Real.sqrt 2⌋ = floorDivSqrt2 a :=
    Int.floor_eq_iff.mpr (floorDivSqrt2_spec a)
  have heq' : ⌊((a : ℝ) / Real.sqrt 2 - s) / (10000 : ℝ)⌋ =
      (floorDivSqrt2 a - s) / 10000 := by
    simpa only [Nat.cast_ofNat, Int.floor_sub_intCast, heq] using
      Int.floor_div_natCast ((a : ℝ) / Real.sqrt 2 - s) 10000
  rw [← heq']
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

/-- The generator's three candidates in each remaining lattice coordinate
include every accepted lattice point, for every integer shift. -/
theorem accepted_base_candidates_bounds (n shift : Zeta8) (ha : accepted n shift = true) :
    let a := n.c1 - n.c3
    let b := n.c1 + n.c3
    let q0 := (floorDivSqrt2 (10000 * a + shift.c1 - shift.c3) - shift.c0) / 10000
    let q2 := (floorDivSqrt2 (10000 * b + shift.c1 + shift.c3) - shift.c2) / 10000
    q0 ≤ n.c0 ∧ n.c0 ≤ q0 + 2 ∧ q2 - 1 ≤ n.c2 ∧ n.c2 ≤ q2 + 1 := by
  dsimp only
  let a := 10000 * (n.c1 - n.c3) + shift.c1 - shift.c3
  let b := 10000 * (n.c1 + n.c3) + shift.c1 + shift.c3
  let q0 := (floorDivSqrt2 a - shift.c0) / 10000
  let q2 := (floorDivSqrt2 b - shift.c2) / 10000
  change q0 ≤ n.c0 ∧ n.c0 ≤ q0 + 2 ∧ q2 - 1 ≤ n.c2 ∧ n.c2 ≤ q2 + 1
  have h0 := floor_shift_bounds a shift.c0
  have h2 := floor_shift_bounds b shift.c2
  change (q0 : ℝ) ≤ ((a : ℝ) / Real.sqrt 2 - shift.c0) / 10000 ∧
    ((a : ℝ) / Real.sqrt 2 - shift.c0) / 10000 < (q0 : ℝ) + 1 at h0
  change (q2 : ℝ) ≤ ((b : ℝ) / Real.sqrt 2 - shift.c2) / 10000 ∧
    ((b : ℝ) / Real.sqrt 2 - shift.c2) / 10000 < (q2 : ℝ) + 1 at h2
  have h := accepted_hidden_bounds n shift ha
  dsimp [shifted, Zeta8.add, Zeta8.scale] at h
  push_cast at h
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : Real.sqrt 2 ≠ 0 := by positivity
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith
  simp only [div_eq_mul_inv, hinv] at h0 h2
  dsimp [a, b] at h0 h2
  push_cast at h0 h2
  have l0 : (q0 : ℝ) - 1 < n.c0 := by nlinarith [h.1, h0.1]
  have u0 : (n.c0 : ℝ) < (q0 : ℝ) + 3 := by nlinarith [h.2.1, h0.2]
  have l2 : (q2 : ℝ) - 2 < n.c2 := by nlinarith [h.2.2.2, h2.1]
  have u2 : (n.c2 : ℝ) < (q2 : ℝ) + 2 := by nlinarith [h.2.2.1, h2.2]
  have l0' : q0 - 1 < n.c0 := by exact_mod_cast l0
  have u0' : n.c0 < q0 + 3 := by exact_mod_cast u0
  have l2' : q2 - 2 < n.c2 := by exact_mod_cast l2
  have u2' : n.c2 < q2 + 2 := by exact_mod_cast u2
  omega

/-- Every accepted base in the integer query box is represented by the
indices and parity reconstruction used by the bounded enumeration. -/
theorem accepted_base_has_indices (n shift : Zeta8) (query : Query)
    (ha : accepted n shift = true)
    (haBox : query.minA ≤ n.c1 - n.c3 ∧ n.c1 - n.c3 ≤ query.maxA)
    (hbBox : query.minB ≤ n.c1 + n.c3 ∧ n.c1 + n.c3 ≤ query.maxB) :
    ∃ ai bi i j : ℕ,
      ai < Int.toNat (query.maxA - query.minA) + 1 ∧
      bi < Int.toNat (query.maxB - query.minB) + 1 ∧ i < 3 ∧ j < 3 ∧
      let a := query.minA + Int.ofNat ai
      let b := query.minB + Int.ofNat bi
      let q0 := (floorDivSqrt2 (10000 * a + shift.c1 - shift.c3) - shift.c0) / 10000
      let q2 := (floorDivSqrt2 (10000 * b + shift.c1 + shift.c3) - shift.c2) / 10000
      (a + b) % 2 = 0 ∧ n.c1 = (a + b) / 2 ∧ n.c3 = (b - a) / 2 ∧
      n.c0 = q0 + Int.ofNat i ∧ n.c2 = q2 + Int.ofNat j - 1 := by
  let a := n.c1 - n.c3
  let b := n.c1 + n.c3
  let q0 := (floorDivSqrt2 (10000 * a + shift.c1 - shift.c3) - shift.c0) / 10000
  let q2 := (floorDivSqrt2 (10000 * b + shift.c1 + shift.c3) - shift.c2) / 10000
  have h := accepted_base_candidates_bounds n shift ha
  change q0 ≤ n.c0 ∧ n.c0 ≤ q0 + 2 ∧ q2 - 1 ≤ n.c2 ∧ n.c2 ≤ q2 + 1 at h
  have hA : 0 ≤ a - query.minA := by dsimp [a]; omega
  have hB : 0 ≤ b - query.minB := by dsimp [b]; omega
  have hI : 0 ≤ n.c0 - q0 := by omega
  have hJ : 0 ≤ n.c2 - q2 + 1 := by omega
  refine ⟨(a - query.minA).toNat, (b - query.minB).toNat,
    (n.c0 - q0).toNat, (n.c2 - q2 + 1).toNat, ?_⟩
  have hA' := Int.toNat_of_nonneg hA
  have hB' := Int.toNat_of_nonneg hB
  have hI' := Int.toNat_of_nonneg hI
  have hJ' := Int.toNat_of_nonneg hJ
  have hcountA : 0 ≤ query.maxA - query.minA := by dsimp [a] at *; omega
  have hcountB : 0 ≤ query.maxB - query.minB := by dsimp [b] at *; omega
  have hcountA' := Int.toNat_of_nonneg hcountA
  have hcountB' := Int.toNat_of_nonneg hcountB
  have haEq : query.minA + Int.ofNat (a - query.minA).toNat = a := by
    rw [Int.ofNat_eq_natCast, hA']
    omega
  have hbEq : query.minB + Int.ofNat (b - query.minB).toNat = b := by
    rw [Int.ofNat_eq_natCast, hB']
    omega
  simp only [haEq, hbEq]
  change _ ∧ _ ∧ _ ∧ _ ∧
    (a + b) % 2 = 0 ∧ n.c1 = (a + b) / 2 ∧ n.c3 = (b - a) / 2 ∧
      n.c0 = q0 + ↑(n.c0 - q0).toNat ∧ n.c2 = q2 + ↑(n.c2 - q2 + 1).toNat - 1
  dsimp [a, b] at *
  omega

private theorem all_positiveWithTie_iff (ms : List Q2) (bs : List Bool)
    (hl : ms.length = bs.length)
    (hn : ∀ m ∈ ms, (m.a : ℝ) + m.b * Real.sqrt 2 ≠ 0) :
    (ms.zip bs).all (fun (m, b) => positiveWithTie m b) = true ↔
      ∀ m ∈ ms, 0 < (m.a : ℝ) + m.b * Real.sqrt 2 := by
  induction ms generalizing bs with
  | nil =>
      simp
  | cons m ms ih =>
      cases bs with
      | nil => simp at hl
      | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hl
          have hm := hn m (by simp)
          have ht : ∀ x ∈ ms, (x.a : ℝ) + x.b * Real.sqrt 2 ≠ 0 := by
            intro x hx
            exact hn x (by simp [hx])
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
            List.mem_cons, forall_eq_or_imp]
          rw [positiveWithTie_iff m b hm, ih bs hl ht]

/-- Away from the boundary, executable acceptance is strict strip membership. -/
theorem accepted_iff_strict_margins (n shift : Zeta8)
    (hn : ∀ m ∈ margins n shift, (m.a : ℝ) + m.b * Real.sqrt 2 ≠ 0) :
    accepted n shift = true ↔
      ∀ m ∈ margins n shift, 0 < (m.a : ℝ) + m.b * Real.sqrt 2 := by
  rw [accepted_eq_margins]
  apply all_positiveWithTie_iff
  · simp [margins]
  · exact hn

theorem step_eq_zeta_pow (k : ℕ) (hk : k < 4) :
    step k = Zeta8.pow Zeta8.zeta k := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> rfl

/-- Every lattice corner of an accepted face is accepted by the window. -/
theorem faceAccepted_corners (base shift : Zeta8) (k l : ℕ)
    (hk : k < 4) (hl : l < 4) (h : faceAccepted base shift k l = true) :
    accepted base shift = true ∧
      accepted (base + Zeta8.pow Zeta8.zeta k) shift = true ∧
      accepted (base + Zeta8.pow Zeta8.zeta l) shift = true ∧
      accepted (base + Zeta8.pow Zeta8.zeta k + Zeta8.pow Zeta8.zeta l) shift = true := by
  simp only [faceAccepted, Bool.and_eq_true] at h
  rw [← step_eq_zeta_pow k hk, ← step_eq_zeta_pow l hl]
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- On an accepted base, the cached-neighbour check is exactly the
four-corner face predicate. -/
theorem cached_face_eq (base shift : Zeta8) (k l : ℕ)
    (hk : k < l) (hl : l < 4) (ha : accepted base shift = true) :
    (#[accepted (base + step 0) shift, accepted (base + step 1) shift,
      accepted (base + step 2) shift, accepted (base + step 3) shift][k]! &&
      #[accepted (base + step 0) shift, accepted (base + step 1) shift,
        accepted (base + step 2) shift, accepted (base + step 3) shift][l]! &&
      accepted (base + step k + step l) shift) = faceAccepted base shift k l := by
  have hk4 : k < 4 := by omega
  interval_cases k <;> interval_cases l <;>
    simp_all [faceAccepted, Bool.and_assoc]

/-- Successful insertion preserves existing tiles and adds exactly the
requested face when its four corners are accepted. -/
theorem appendFace_mem_iff (base shift : Zeta8) (k l : ℕ)
    (hk : k < l) (hl : l < 4) (ha : accepted base shift = true)
    (maxTiles : ℕ) (tiles result : Array AmmannBeenker.Tile)
    (h : appendFace base shift
      #[accepted (base + step 0) shift, accepted (base + step 1) shift,
        accepted (base + step 2) shift, accepted (base + step 3) shift]
      k l hk hl maxTiles tiles = some result) (tile : AmmannBeenker.Tile) :
    tile ∈ result ↔ tile ∈ tiles ∨
      (tile = ⟨base, k, l, hk, hl⟩ ∧ faceAccepted base shift k l = true) := by
  unfold appendFace at h
  rw [cached_face_eq base shift k l hk hl ha] at h
  split at h
  · rename_i hface
    split at h
    · contradiction
    · simp only [Option.some.injEq] at h
      subst result
      simp [Array.mem_push, hface]
  · rename_i hface
    simp only [Option.some.injEq] at h
    subst result
    simp [hface]

/-- The six-face pass retains its input and appends exactly the accepted
faces at the given base, provided it succeeds within the tile limit. -/
theorem appendFaces_mem_iff (base shift : Zeta8)
    (ha : accepted base shift = true) (maxTiles : ℕ)
    (tiles result : Array AmmannBeenker.Tile)
    (h : appendFaces base shift
      #[accepted (base + step 0) shift, accepted (base + step 1) shift,
        accepted (base + step 2) shift, accepted (base + step 3) shift]
      maxTiles tiles = some result) (tile : AmmannBeenker.Tile) :
    tile ∈ result ↔ tile ∈ tiles ∨
      (tile.base = base ∧ faceAccepted base shift tile.k tile.l = true) := by
  let ns := #[accepted (base + step 0) shift, accepted (base + step 1) shift,
    accepted (base + step 2) shift, accepted (base + step 3) shift]
  change appendFaces base shift ns maxTiles tiles = some result at h
  cases h1 : appendFace base shift ns 0 1 (by decide) (by decide) maxTiles tiles with
  | none => simp [appendFaces, h1] at h
  | some t1 =>
    cases h2 : appendFace base shift ns 0 2 (by decide) (by decide) maxTiles t1 with
    | none => simp [appendFaces, h1, h2] at h
    | some t2 =>
      cases h3 : appendFace base shift ns 0 3 (by decide) (by decide) maxTiles t2 with
      | none => simp [appendFaces, h1, h2, h3] at h
      | some t3 =>
        cases h4 : appendFace base shift ns 1 2 (by decide) (by decide) maxTiles t3 with
        | none => simp [appendFaces, h1, h2, h3, h4] at h
        | some t4 =>
          cases h5 : appendFace base shift ns 1 3 (by decide) (by decide) maxTiles t4 with
          | none => simp [appendFaces, h1, h2, h3, h4, h5] at h
          | some t5 =>
            have h6 : appendFace base shift ns 2 3 (by decide) (by decide) maxTiles t5 =
                some result := by simpa [appendFaces, h1, h2, h3, h4, h5] using h
            have p1 := appendFace_mem_iff base shift 0 1 (by decide) (by decide)
              ha maxTiles tiles t1 h1 tile
            have p2 := appendFace_mem_iff base shift 0 2 (by decide) (by decide)
              ha maxTiles t1 t2 h2 tile
            have p3 := appendFace_mem_iff base shift 0 3 (by decide) (by decide)
              ha maxTiles t2 t3 h3 tile
            have p4 := appendFace_mem_iff base shift 1 2 (by decide) (by decide)
              ha maxTiles t3 t4 h4 tile
            have p5 := appendFace_mem_iff base shift 1 3 (by decide) (by decide)
              ha maxTiles t4 t5 h5 tile
            have p6 := appendFace_mem_iff base shift 2 3 (by decide) (by decide)
              ha maxTiles t5 result h6 tile
            rw [p5, p4, p3, p2, p1] at p6
            rw [p6]
            constructor
            · intro ht
              rcases ht with (((((ht | ⟨rfl, hf⟩) | ⟨rfl, hf⟩) |
                  ⟨rfl, hf⟩) | ⟨rfl, hf⟩) | ⟨rfl, hf⟩) | ⟨rfl, hf⟩
              · exact Or.inl ht
              all_goals exact Or.inr ⟨rfl, hf⟩
            · rintro (ht | ⟨hb, hf⟩)
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ht)))))
              · cases tile with
                | mk b k l hk hl =>
                  dsimp only at hb hf
                  subst b
                  have hk4 : k < 4 := by omega
                  interval_cases k <;> interval_cases l <;> simp_all

/-- Successful processing of a base appends exactly its accepted faces. -/
theorem appendBase_mem_iff (base shift : Zeta8) (maxTiles : ℕ)
    (tiles result : Array AmmannBeenker.Tile)
    (h : appendBase base shift maxTiles tiles = some result)
    (tile : AmmannBeenker.Tile) :
    tile ∈ result ↔ tile ∈ tiles ∨
      (tile.base = base ∧ faceAccepted base shift tile.k tile.l = true) := by
  by_cases ha : accepted base shift = true
  · have hf : appendFaces base shift
        #[accepted (base + step 0) shift, accepted (base + step 1) shift,
          accepted (base + step 2) shift, accepted (base + step 3) shift]
        maxTiles tiles = some result := by
      simpa [appendBase, ha] using h
    exact appendFaces_mem_iff base shift ha maxTiles tiles result hf tile
  · have hf : faceAccepted base shift tile.k tile.l ≠ true := by
      simp [faceAccepted, ha]
    have ht : tiles = result := by simpa [appendBase, ha] using h
    subst result
    simp [hf]

private theorem range_list_mem_iff (indices : List ℕ)
    (visit : ℕ → Array AmmannBeenker.Tile → Option (Array AmmannBeenker.Tile))
    (P : ℕ → AmmannBeenker.Tile → Prop)
    (hvisit : ∀ i initial result, visit i initial = some result → ∀ tile,
      tile ∈ result ↔ tile ∈ initial ∨ P i tile)
    (initial result : Array AmmannBeenker.Tile)
    (h : rangeResult (forIn indices (none, initial) (rangeStep visit) :
      Id (Option (Option (Array AmmannBeenker.Tile)) × Array AmmannBeenker.Tile)) = some result)
    (tile : AmmannBeenker.Tile) :
    tile ∈ result ↔ tile ∈ initial ∨ ∃ i ∈ indices, P i tile := by
  induction indices generalizing initial with
  | nil =>
    simp [List.forIn_nil, rangeResult, pure, Pure.pure] at h
    subst result
    simp
  | cons i indices ih =>
    cases hv : visit i initial with
    | none =>
      simp [List.forIn_cons, rangeStep, rangeResult, hv,
        bind, Bind.bind, pure, Pure.pure] at h
    | some next =>
      have hnext : rangeResult (forIn indices (none, next) (rangeStep visit) :
          Id (Option (Option (Array AmmannBeenker.Tile)) × Array AmmannBeenker.Tile)) =
          some result := by
        simpa [List.forIn_cons, rangeStep, hv,
          bind, Bind.bind, pure, Pure.pure, Id.instMonad] using h
      rw [ih next hnext, hvisit i initial next hv tile]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

/-- A successful range pass retains the input and includes exactly the
elements contributed by its visited indices. -/
theorem appendRange_mem_iff (count : ℕ)
    (visit : ℕ → Array AmmannBeenker.Tile → Option (Array AmmannBeenker.Tile))
    (P : ℕ → AmmannBeenker.Tile → Prop)
    (hvisit : ∀ i initial result, visit i initial = some result → ∀ tile,
      tile ∈ result ↔ tile ∈ initial ∨ P i tile)
    (initial result : Array AmmannBeenker.Tile)
    (h : appendRange count visit initial = some result)
    (tile : AmmannBeenker.Tile) :
    tile ∈ result ↔ tile ∈ initial ∨ ∃ i < count, P i tile := by
  have hr : rangeResult (forIn [0:count] (none, initial) (rangeStep visit) :
      Id (Option (Option (Array AmmannBeenker.Tile)) × Array AmmannBeenker.Tile)) =
      some result := h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
  have hl := range_list_mem_iff _ visit P hvisit initial result hr tile
  simpa [Std.Legacy.Range.size] using hl

/-- A successful candidate pass appends exactly accepted faces of the nine
reconstructed bases, and appends none for an odd-parity coordinate pair. -/
theorem appendCandidates_mem_iff (a b : ℤ) (shift : Zeta8) (maxTiles : ℕ)
    (initial result : Array AmmannBeenker.Tile)
    (h : appendCandidates a b shift maxTiles initial = some result)
    (tile : AmmannBeenker.Tile) :
    let c0 := (floorDivSqrt2 (10000 * a + shift.c1 - shift.c3) - shift.c0) / 10000
    let c2 := (floorDivSqrt2 (10000 * b + shift.c1 + shift.c3) - shift.c2) / 10000
    tile ∈ result ↔ tile ∈ initial ∨
      ((a + b) % 2 = 0 ∧ ∃ i < 3, ∃ j < 3,
        tile.base = candidateBase a b c0 c2 i j ∧
          faceAccepted tile.base shift tile.k tile.l = true) := by
  dsimp only
  let c0 := (floorDivSqrt2 (10000 * a + shift.c1 - shift.c3) - shift.c0) / 10000
  let c2 := (floorDivSqrt2 (10000 * b + shift.c1 + shift.c3) - shift.c2) / 10000
  by_cases hp : (a + b) % 2 = 0
  · have h' : appendRange 3 (fun i tiles =>
        appendRange 3 (fun j tiles =>
          appendBase (candidateBase a b c0 c2 i j) shift maxTiles tiles) tiles)
        initial = some result := by
      simpa [appendCandidates, hp, c0, c2] using h
    have hinner : ∀ i initial result,
        appendRange 3 (fun j tiles =>
          appendBase (candidateBase a b c0 c2 i j) shift maxTiles tiles) initial = some result →
        ∀ tile, tile ∈ result ↔ tile ∈ initial ∨
          ∃ j < 3, tile.base = candidateBase a b c0 c2 i j ∧
            faceAccepted tile.base shift tile.k tile.l = true := by
      intro i ini res hi t
      apply appendRange_mem_iff
      · intro j xs ys hj t'
        have hf := appendBase_mem_iff (candidateBase a b c0 c2 i j)
          shift maxTiles xs ys hj t'
        rw [hf]
        constructor
        · rintro (ht | ⟨he, heface⟩)
          · exact Or.inl ht
          · exact Or.inr ⟨he, by simpa [he] using heface⟩
        · rintro (ht | ⟨he, heface⟩)
          · exact Or.inl ht
          · exact Or.inr ⟨he, by simpa [he] using heface⟩
      · exact hi
    have hout := appendRange_mem_iff 3 _ _ hinner initial result h' tile
    simpa [hp] using hout
  · have ht : initial = result := by simpa [appendCandidates, hp] using h
    subst result
    simp [hp]

/-- On success, the bounded generator emits exactly the accepted faces of its
parity-compatible reconstructed candidate bases. -/
theorem generateBox_indices_iff (query : Query) (shift : Zeta8)
    (maxCandidates maxTiles : ℕ) (result : Array AmmannBeenker.Tile)
    (h : generateBox query shift maxCandidates maxTiles = some result)
    (tile : AmmannBeenker.Tile) :
    tile ∈ result ↔
      ∃ ai < Int.toNat (query.maxA - query.minA) + 1,
      ∃ bi < Int.toNat (query.maxB - query.minB) + 1,
        let a := query.minA + Int.ofNat ai
        let b := query.minB + Int.ofNat bi
        let c0 := (floorDivSqrt2 (10000 * a + shift.c1 - shift.c3) - shift.c0) / 10000
        let c2 := (floorDivSqrt2 (10000 * b + shift.c1 + shift.c3) - shift.c2) / 10000
        (a + b) % 2 = 0 ∧ ∃ i < 3, ∃ j < 3,
          tile.base = candidateBase a b c0 c2 i j ∧
            faceAccepted tile.base shift tile.k tile.l = true := by
  let countA := Int.toNat (query.maxA - query.minA) + 1
  let countB := Int.toNat (query.maxB - query.minB) + 1
  let P := fun (ai bi : ℕ) (t : AmmannBeenker.Tile) =>
    let a := query.minA + Int.ofNat ai
    let b := query.minB + Int.ofNat bi
    let c0 := (floorDivSqrt2 (10000 * a + shift.c1 - shift.c3) - shift.c0) / 10000
    let c2 := (floorDivSqrt2 (10000 * b + shift.c1 + shift.c3) - shift.c2) / 10000
    (a + b) % 2 = 0 ∧ ∃ i < 3, ∃ j < 3,
      t.base = candidateBase a b c0 c2 i j ∧
        faceAccepted t.base shift t.k t.l = true
  have hv : ∀ ai bi xs ys,
      appendCandidates (query.minA + Int.ofNat ai) (query.minB + Int.ofNat bi)
        shift maxTiles xs = some ys →
      ∀ t, t ∈ ys ↔ t ∈ xs ∨ P ai bi t := by
    intro ai bi xs ys he t
    exact appendCandidates_mem_iff _ _ shift maxTiles xs ys he t
  have hrow : ∀ ai xs ys,
      appendRange countB (fun bi tiles =>
        appendCandidates (query.minA + Int.ofNat ai) (query.minB + Int.ofNat bi)
          shift maxTiles tiles) xs = some ys →
      ∀ t, t ∈ ys ↔ t ∈ xs ∨ ∃ bi < countB, P ai bi t := by
    intro ai xs ys he t
    exact appendRange_mem_iff countB _ _ (hv ai) xs ys he t
  by_cases hA : query.maxA < query.minA
  · simp [generateBox, hA] at h
  by_cases hB : query.maxB < query.minB
  · simp [generateBox, hA, hB] at h
  by_cases hc : maxCandidates < countA * countB * 9
  · simp [generateBox, hA, hB, countA, countB, hc] at h
  have hr : appendRange countA (fun ai tiles =>
      appendRange countB (fun bi tiles =>
        appendCandidates (query.minA + Int.ofNat ai) (query.minB + Int.ofNat bi)
          shift maxTiles tiles) tiles) #[] = some result := by
    simpa [generateBox, hA, hB, countA, countB, hc] using h
  have he := appendRange_mem_iff countA _ _ hrow #[] result hr tile
  simpa [P, countA, countB] using he

/-- A successful bounded generation emits a tile exactly when its base is
inside the integer query box and all four face corners are accepted. -/
theorem mem_generateBox_iff (query : Query) (shift : Zeta8)
    (maxCandidates maxTiles : ℕ) (result : Array AmmannBeenker.Tile)
    (h : generateBox query shift maxCandidates maxTiles = some result)
    (tile : AmmannBeenker.Tile) :
    tile ∈ result ↔
      query.minA ≤ tile.base.c1 - tile.base.c3 ∧
      tile.base.c1 - tile.base.c3 ≤ query.maxA ∧
      query.minB ≤ tile.base.c1 + tile.base.c3 ∧
      tile.base.c1 + tile.base.c3 ≤ query.maxB ∧
      faceAccepted tile.base shift tile.k tile.l = true := by
  have hA : query.minA ≤ query.maxA := by
    by_contra hn
    have hn' : query.maxA < query.minA := by omega
    simp [generateBox, hn'] at h
  have hB : query.minB ≤ query.maxB := by
    by_contra hn
    have hn' : query.maxB < query.minB := by omega
    simp [generateBox, hn'] at h
  rw [generateBox_indices_iff query shift maxCandidates maxTiles result h tile]
  constructor
  · rintro ⟨ai, hai, bi, hbi, hp, i, hi, j, hj, he, hf⟩
    have h1 := congrArg Zeta8.c1 he
    have h3 := congrArg Zeta8.c3 he
    dsimp [candidateBase] at h1 h3
    simp only [Int.ofNat_eq_natCast] at hp h1 h3
    have ha : tile.base.c1 - tile.base.c3 = query.minA + (ai : ℤ) := by omega
    have hb : tile.base.c1 + tile.base.c3 = query.minB + (bi : ℤ) := by omega
    have haNonneg : 0 ≤ query.maxA - query.minA := by omega
    have hbNonneg : 0 ≤ query.maxB - query.minB := by omega
    have hca := Int.toNat_of_nonneg haNonneg
    have hcb := Int.toNat_of_nonneg hbNonneg
    exact ⟨by omega, by omega, by omega, by omega, hf⟩
  · rintro ⟨ha0, ha1, hb0, hb1, hf⟩
    have haccepted : accepted tile.base shift = true := by
      simp only [faceAccepted, Bool.and_eq_true] at hf
      exact hf.1.1.1
    obtain ⟨ai, bi, i, j, hai, hbi, hi, hj, hp, h1, h3, h0, h2⟩ :=
      accepted_base_has_indices tile.base shift query haccepted ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    refine ⟨ai, hai, bi, hbi, hp, i, hi, j, hj, ?_, hf⟩
    cases he : tile.base with
    | mk x0 x1 x2 x3 =>
      simp only [he] at h0 h1 h2 h3 ⊢
      simp only [candidateBase, Zeta8.mk.injEq]
      exact ⟨h0, h1, h2, h3⟩

/-- Every actual window margin is nonzero for every integer slider position. -/
theorem slider_margins_nonsingular (n : Zeta8) (u v : ℤ) (margin : Q2)
    (hm : margin ∈ margins n (sliderShift u v)) :
    (margin.a : ℝ) + margin.b * Real.sqrt 2 ≠ 0 := by
  intro h
  have hz := (sqrt2_eq_zero_iff margin.a margin.b).mp h
  simp only [margins, shifted, sliderShift, Zeta8.add, Zeta8.scale,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h <;> subst margin <;>
    dsimp at hz <;> omega

theorem default_margins_nonsingular (n : Zeta8) (margin : Q2)
    (hm : margin ∈ margins n defaultShift) :
    (margin.a : ℝ) + margin.b * Real.sqrt 2 ≠ 0 := by
  apply slider_margins_nonsingular n 0 0 margin
  simpa [sliderShift, defaultShift] using hm

end Tessella.Exact.AmmannBeenkerWindow
