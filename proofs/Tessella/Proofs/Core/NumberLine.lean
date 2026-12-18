module

public import Tessella.Exact.NumberLine
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

public section

namespace Tessella.Proofs.NumberLine

open Tessella.Exact.NumberLine

theorem commonStep_iff (x : ℝ) :
    (∃ (s : ℝ) (p q : ℕ), 0 < s ∧ 0 < p ∧ 0 < q ∧
      (q : ℝ) * s = 1 ∧ (p : ℝ) * s = x) ↔
    ∃ (p q : ℕ), 0 < p ∧ 0 < q ∧ x = (p : ℝ) / q := by
  constructor
  · rintro ⟨s, p, q, hs, hp, hq, hu, hx⟩
    refine ⟨p, q, hp, hq, (eq_div_iff (by positivity)).2 ?_⟩
    calc
      x * q = p * (q * s) := by rw [← hx]; ring
      _ = p := by simp [hu]
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    refine ⟨1 / (q : ℝ), p, q, by positivity, hp, hq, ?_, ?_⟩
    · field_simp
    · ring

theorem midpoint_between {a b : ℚ} (h : a < b) :
    a < Exact.NumberLine.midpoint a b ∧ Exact.NumberLine.midpoint a b < b := by
  unfold Exact.NumberLine.midpoint
  constructor <;> linarith

/-- Closed pieces of the final diagram: the four corner triangles, in order, and
the central diamond. Each corner inequality cuts the corresponding unit legs. -/
def inPiece (i : Fin 5) (x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 2 ∧ 0 ≤ y ∧ y ≤ 2 ∧
    match i.val with
    | 0 => x + y ≤ 1
    | 1 => y + 1 ≤ x
    | 2 => 3 ≤ x + y
    | 3 => x + 1 ≤ y
    | _ => 1 ≤ x + y ∧ x ≤ y + 1 ∧ x + y ≤ 3 ∧ y ≤ x + 1

theorem rearrangement_covers (x y : ℝ) :
    (∃ i, inPiece i x y) ↔ 0 ≤ x ∧ x ≤ 2 ∧ 0 ≤ y ∧ y ≤ 2 := by
  constructor
  · rintro ⟨i, hx, hx', hy, hy', _⟩
    exact ⟨hx, hx', hy, hy'⟩
  · rintro ⟨hx, hx', hy, hy'⟩
    by_cases h0 : x + y ≤ 1
    · exact ⟨0, hx, hx', hy, hy', h0⟩
    by_cases h1 : y + 1 ≤ x
    · exact ⟨1, hx, hx', hy, hy', h1⟩
    by_cases h2 : 3 ≤ x + y
    · exact ⟨2, hx, hx', hy, hy', h2⟩
    by_cases h3 : x + 1 ≤ y
    · exact ⟨3, hx, hx', hy, hy', h3⟩
    exact ⟨4, hx, hx', hy, hy', by linarith, by linarith, by linarith, by linarith⟩

def inInterior (i : Fin 5) (x y : ℝ) : Prop :=
  0 < x ∧ x < 2 ∧ 0 < y ∧ y < 2 ∧
    match i.val with
    | 0 => x + y < 1
    | 1 => y + 1 < x
    | 2 => 3 < x + y
    | 3 => x + 1 < y
    | _ => 1 < x + y ∧ x < y + 1 ∧ x + y < 3 ∧ y < x + 1

theorem rearrangement_disjoint {i j : Fin 5} (h : i ≠ j) (x y : ℝ) :
    ¬ (inInterior i x y ∧ inInterior j x y) := by
  fin_cases i <;> fin_cases j <;> simp [inInterior] at h ⊢ <;> intros <;> linarith

def edge (a b : Point) : Point := (b.1 - a.1, b.2 - a.2)
def dot (a b : Point) : Int := a.1 * b.1 + a.2 * b.2
private def cross (a b : Point) : Int := a.1 * b.2 - a.2 * b.1
def doubleArea (vertices : List Point) : Int :=
  ((vertices.zip (vertices.drop 1 ++ vertices.take 1)).map fun (a, b) => cross a b).sum

theorem diagonal_geometry :
    let sides := (diagonalSquare.zip (diagonalSquare.drop 1 ++ diagonalSquare.take 1)).map
      fun (a, b) => edge a b
    sides.map (fun v => dot v v) = [2, 2, 2, 2] ∧
    (sides.zip (sides.drop 1 ++ sides.take 1)).map (fun (u, v) => dot u v) = [0, 0, 0, 0] ∧
    doubleArea diagonalSquare = 4 ∧
    initialTriangles.map (fun (a, b, c) => doubleArea [a, b, c]) = [1, 1, 1, 1] ∧
    finalTriangles.map (fun (a, b, c) => doubleArea [a, b, c]) = [1, 1, 1, 1] := by
  decide

theorem approximation_sign (n : ℕ) :
    areaDifference (approximation n).1 (approximation n).2 = -((-1 : ℤ)^n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [approximation, nextApproximation, areaDifference, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat] at ih ⊢
    calc
      _ = -((↑(approximation n).1 : ℤ)^2 - 2 * (↑(approximation n).2 : ℤ)^2) := by ring
      _ = _ := by rw [ih, pow_succ]; ring

theorem approximation_growth (n : ℕ) :
    0 < (approximation n).1 ∧ n + 1 ≤ (approximation n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [approximation, nextApproximation]
    omega

theorem approximation_error (n : ℕ) :
    let p : ℝ := (approximation n).1
    let q : ℝ := (approximation n).2
    |p / q - Real.sqrt 2| = 1 / (q^2 * (p / q + Real.sqrt 2)) := by
  dsimp only
  set p := ((approximation n).1 : ℝ) with hpDef
  set q := ((approximation n).2 : ℝ) with hqDef
  have hp : 0 < p := by rw [hpDef]; exact_mod_cast (approximation_growth n).1
  have hq : 0 < q := by
    rw [hqDef]
    exact_mod_cast (show 0 < (approximation n).2 by have := (approximation_growth n).2; omega)
  have hnorm : p^2 - 2*q^2 = -((-1 : ℝ)^n) := by
    rw [hpDef, hqDef]
    have h := congrArg (fun z : ℤ => (z : ℝ)) (approximation_sign n)
    simpa [areaDifference] using h
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < q^2 * (p / q + Real.sqrt 2) := by positivity
  apply (eq_div_iff hpos.ne').2
  calc
    _ = |(p / q - Real.sqrt 2) * (q^2 * (p / q + Real.sqrt 2))| := by
      rw [abs_mul, abs_of_pos hpos]
    _ = |p^2 - 2*q^2| := by
      congr 1
      calc
        _ = p^2 - q^2 * (Real.sqrt 2)^2 := by field_simp; ring
        _ = _ := by rw [hs]; ring
    _ = 1 := by rw [hnorm, abs_neg, abs_pow]; norm_num

open Filter Topology in
theorem approximation_converges :
    Tendsto (fun n : ℕ => ((approximation n).1 : ℝ) / (approximation n).2)
      atTop (𝓝 (Real.sqrt 2)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg)
    (g := fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1))
  intro n
  rw [Real.dist_eq, approximation_error]
  have hq : ((n + 1 : ℕ) : ℝ) ≤ (approximation n).2 := by
    exact_mod_cast (approximation_growth n).2
  have hq1 : (1 : ℝ) ≤ (approximation n).2 :=
    (by exact_mod_cast (show 1 ≤ n + 1 by omega) : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)).trans hq
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num [Real.le_sqrt]
  have hpq : 0 ≤ ((approximation n).1 : ℝ) / (approximation n).2 := by positivity
  apply one_div_le_one_div_of_le (by positivity)
  refine hq.trans ?_
  calc
    _ ≤ ((approximation n).2 : ℝ)^2 := by nlinarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)

theorem even_of_square_eq_twice_square {p q : ℕ} (h : p^2 = 2 * q^2) :
    Even p ∧ Even q := by
  have hp : Even p := (Nat.even_pow' (by decide : 2 ≠ 0)).mp ⟨q^2, by omega⟩
  obtain ⟨k, hk⟩ := hp
  have hq : q^2 = 2 * k^2 := by rw [hk] at h; nlinarith
  exact ⟨⟨k, hk⟩, (Nat.even_pow' (by decide : 2 ≠ 0)).mp ⟨k^2, by omega⟩⟩

theorem no_common_step : ¬ ∃ (s : ℝ) (p q : ℕ), 0 < s ∧ 0 < p ∧ 0 < q ∧
    (q : ℝ) * s = 1 ∧ (p : ℝ) * s = Real.sqrt 2 := by
  intro h
  obtain ⟨p, q, _, _, hEq⟩ := (commonStep_iff _).1 h
  exact irrational_sqrt_two ⟨(p : ℚ) / q, by push_cast; exact hEq.symm⟩

theorem no_positive_square_ratio {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    p^2 ≠ 2 * q^2 := by
  intro h
  have hr : (p : ℝ)^2 = 2 * (q : ℝ)^2 := by exact_mod_cast h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : ((p : ℝ) / q)^2 = 2 := by rw [div_pow, hr]; field_simp
  have he : Real.sqrt 2 = (p : ℝ) / q := by rw [← hs, Real.sqrt_sq (by positivity)]
  exact no_common_step ((commonStep_iff _).2 ⟨p, q, hp, hq, he⟩)

end Tessella.Proofs.NumberLine
