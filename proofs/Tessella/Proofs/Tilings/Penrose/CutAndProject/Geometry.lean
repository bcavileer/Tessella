module

public import Tessella.Proofs.Tilings.Penrose.CutAndProject.Window

/-! Page and internal coordinates of the five-dimensional lattice. -/

public section

namespace Tessella.Exact.PenroseWindow

open scoped BigOperators

@[expose] noncomputable def directionX : Fin 5 → ℝ :=
  ![1, (Real.sqrt 5 - 1) / 4, -(Real.sqrt 5 + 1) / 4,
    -(Real.sqrt 5 + 1) / 4, (Real.sqrt 5 - 1) / 4]

@[expose] noncomputable def directionY : Fin 5 → ℝ :=
  ![0, 1, (Real.sqrt 5 - 1) / 2, -(Real.sqrt 5 - 1) / 2, -1]

@[expose] noncomputable def sine72 : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 8)

@[expose] noncomputable def pageDirection (j : Fin 5) : ℝ × ℝ :=
  (directionX j, sine72 * directionY j)

@[expose] def hiddenIndex (j : Fin 5) : Fin 5 := ⟨(2 * j.val) % 5, Nat.mod_lt _ (by decide)⟩

@[expose] noncomputable def hiddenDirection (j : Fin 5) : ℝ × ℝ × ℝ :=
  ((pageDirection (hiddenIndex j)).1, (pageDirection (hiddenIndex j)).2, 1)

@[expose] noncomputable def pagePoint (n : Fin 5 → ℝ) : ℝ × ℝ :=
  (∑ j, n j * (pageDirection j).1, ∑ j, n j * (pageDirection j).2)

@[expose] noncomputable def hiddenPoint (n : Fin 5 → ℝ) : ℝ × ℝ × ℝ :=
  (∑ j, n j * (hiddenDirection j).1,
    ∑ j, n j * (hiddenDirection j).2.1, ∑ j, n j)

@[expose] noncomputable def facetDotReal (a b : Fin 5) (n : Fin 5 → ℝ) : ℝ :=
  ∑ j, (facetCoefficient a b j).toReal * n j

theorem sine72_pos : 0 < sine72 := by
  unfold sine72
  apply Real.sqrt_pos.mpr
  positivity

theorem sine72_sq : sine72 ^ 2 = (5 + Real.sqrt 5) / 8 := by
  exact Real.sq_sqrt (by positivity)

theorem pageDirection_sum : (∑ j, (pageDirection j).1) = 0 ∧
    (∑ j, (pageDirection j).2) = 0 := by
  simp [Fin.sum_univ_succ, pageDirection, directionX, directionY]
  constructor <;> ring

theorem pageDirection_unit (j : Fin 5) :
    (pageDirection j).1 ^ 2 + (pageDirection j).2 ^ 2 = 1 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  fin_cases j
  all_goals norm_num [pageDirection, directionX, directionY]
  all_goals ring_nf
  all_goals simp only [sine72_sq, hs]
  all_goals ring_nf
  all_goals simp only [hs]
  all_goals ring

/-- The physical and internal projections together retain every coordinate. -/
theorem projection_reconstruction (n : Fin 5 → ℝ) (j : Fin 5) :
    n j =
      (2 / 5) * ((pagePoint n).1 * (pageDirection j).1 +
        (pagePoint n).2 * (pageDirection j).2) +
      (2 / 5) * ((hiddenPoint n).1 * (hiddenDirection j).1 +
        (hiddenPoint n).2.1 * (hiddenDirection j).2.1) +
      (hiddenPoint n).2.2 / 5 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  fin_cases j
  all_goals norm_num [pagePoint, hiddenPoint, hiddenDirection, hiddenIndex,
    Fin.sum_univ_succ, pageDirection, directionX, directionY]
  all_goals ring_nf
  all_goals simp only [sine72_sq, hs]
  all_goals ring_nf
  all_goals simp only [hs]
  all_goals ring

theorem projections_injective (n m : Fin 5 → ℝ)
    (hp : pagePoint n = pagePoint m) (hh : hiddenPoint n = hiddenPoint m) : n = m := by
  funext j
  rw [projection_reconstruction n j, hp, hh, ← projection_reconstruction m j]

/-- The five page directions form a tight frame with constant {lean}`5/2`. -/
theorem gridDot_sq_sum (w : ℝ × ℝ) :
    (∑ j, (w.1 * (pageDirection j).1 + w.2 * (pageDirection j).2) ^ 2) =
      (5 / 2) * (w.1 ^ 2 + w.2 ^ 2) := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  norm_num [Fin.sum_univ_succ, pageDirection, directionX, directionY]
  ring_nf
  simp only [sine72_sq, hs]
  ring_nf
  simp only [hs]
  ring

theorem zeta_squared_value :
    Tessella.Proofs.P2.ζ ^ 2 =
      (((Real.sqrt 5 - 1) / 4 : ℝ) : ℂ) + (sine72 : ℂ) * Complex.I := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring,
      Real.cos_two_mul, Real.cos_pi_div_five]
    nlinarith
  have hsin : Real.sin (2 * Real.pi / 5) = sine72 := by
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    rw [hcos] at h
    have hp : 0 < Real.sin (2 * Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    nlinarith [sine72_sq, sine72_pos]
  have he : Tessella.Proofs.P2.ζ ^ 2 =
      Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [Tessella.Proofs.P2.ζ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]

theorem pageStep_toRealProd (j : Fin 5) :
    Complex.equivRealProd (Zeta10.toComplex (pageStep j)) = pageDirection j := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs]
  have hs4 : Real.sqrt 5 ^ 4 = 25 := by
    calc
      Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hs]; norm_num
  have hy3 : sine72 ^ 3 = ((5 + Real.sqrt 5) / 8) * sine72 := by
    rw [pow_succ, sine72_sq]
  have hy4 : sine72 ^ 4 = ((5 + Real.sqrt 5) / 8) ^ 2 := by
    calc
      sine72 ^ 4 = (sine72 ^ 2) ^ 2 := by ring
      _ = _ := by rw [sine72_sq]
  rw [pageStep, Zeta10.toComplex_pow, Zeta10.toComplex_zeta,
    show Tessella.Proofs.P2.ζ ^ (2 * j.val) = (Tessella.Proofs.P2.ζ ^ 2) ^ j.val
      by rw [pow_mul], zeta_squared_value]
  fin_cases j
  all_goals apply Prod.ext
  all_goals norm_num [Complex.equivRealProd, pageDirection, directionX, directionY,
    Complex.mul_re, Complex.mul_im, pow_succ]
  all_goals ring_nf
  all_goals simp only [sine72_sq, hy3, hy4, hs, hs3, hs4]
  all_goals ring_nf
  all_goals simp only [hs]
  all_goals ring

theorem pageStep_normSq (j : Fin 5) :
    Complex.normSq (Zeta10.toComplex (pageStep j)) = 1 := by
  have h := pageStep_toRealProd j
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change (Zeta10.toComplex (pageStep j)).re = _ at hx
  change (Zeta10.toComplex (pageStep j)).im = _ at hy
  rw [Complex.normSq_apply, hx, hy]
  nlinarith [pageDirection_unit j]

theorem facetCoefficient_active (a b : Fin 5) :
    facetCoefficient a b a = QuadraticInt.zero ∧
      facetCoefficient a b b = QuadraticInt.zero := by
  fin_cases a <;> fin_cases b <;>
    norm_num [facetCoefficient, sineRatio, QuadraticInt.add, QuadraticInt.sub,
      QuadraticInt.zero]

theorem facetDot_toReal (a b : Fin 5) (n : Grid5) :
    (facetDot a b n).toReal = facetDotReal a b (fun j => (n j : ℝ)) := by
  simp [facetDot, facetDotReal, List.finRange, Fin.sum_univ_succ,
    QuadraticInt.toReal_add, QuadraticInt.toReal_scale, mul_comm]
  ring

theorem facetDotReal_add (a b : Fin 5) (n m : Fin 5 → ℝ) :
    facetDotReal a b (fun j => n j + m j) =
      facetDotReal a b n + facetDotReal a b m := by
  simp [facetDotReal, mul_add, Finset.sum_add_distrib]

theorem facetDotReal_smul (a b : Fin 5) (r : ℝ) (n : Fin 5 → ℝ) :
    facetDotReal a b (fun j => r * n j) = r * facetDotReal a b n := by
  simp [facetDotReal, Finset.mul_sum, mul_left_comm]

set_option maxHeartbeats 1000000 in
/-- Each facet normal annihilates both page-space rows. -/
theorem facetDotReal_page (a b : Fin 5) :
    facetDotReal a b (fun j => (pageDirection j).1) = 0 ∧
      facetDotReal a b (fun j => (pageDirection j).2) = 0 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  fin_cases a <;> fin_cases b
  all_goals
    norm_num [facetDotReal, Fin.sum_univ_succ, facetCoefficient, sineRatio,
      QuadraticInt.toReal, QuadraticInt.add, QuadraticInt.sub,
      pageDirection, directionX, directionY]
    try constructor
    all_goals
      first | nlinarith | (ring_nf; nlinarith [congrArg (fun x : ℝ => sine72 * x) hs])

end Tessella.Exact.PenroseWindow
