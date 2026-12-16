module

public import Tessella.Proofs.Tilings.AmmannBeenker.FaceDomain
public import Tessella.Proofs.Core.CutAndProject.Potential
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-! A piecewise-affine potential for the Ammann–Beenker multigrid. -/

public section

namespace Tessella.Exact.AmmannBeenkerWindow

open Filter Set Tessella.Proofs.CutAndProject
open scoped BigOperators Topology

/-- Directions of the four page-space grid families. -/
@[expose] noncomputable def pageDirection : Fin 4 → ℝ × ℝ :=
  ![(1, 0), (Real.sqrt 2 / 2, Real.sqrt 2 / 2),
    (0, 1), (-Real.sqrt 2 / 2, Real.sqrt 2 / 2)]

@[expose] noncomputable def gridDot (j : Fin 4) (w : ℝ × ℝ) : ℝ :=
  w.1 * (pageDirection j).1 + w.2 * (pageDirection j).2

/-- The page directions form a tight frame of squared frame constant two. -/
theorem gridDot_sq_sum (w : ℝ × ℝ) :
    ∑ j : Fin 4, gridDot j w ^ 2 = 2 * (w.1 ^ 2 + w.2 ^ 2) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hx := congrArg (fun z : ℝ => z * w.1 ^ 2) hs
  have hy := congrArg (fun z : ℝ => z * w.2 ^ 2) hs
  simp [Fin.sum_univ_succ, gridDot, pageDirection]
  nlinarith

/-- The page and hidden projections are orthogonal. -/
theorem gridDot_hidden_sum (w : ℝ × ℝ) :
    (∑ j : Fin 4, gridDot j w * (hiddenDirection j.val).1) = 0 ∧
      (∑ j : Fin 4, gridDot j w * (hiddenDirection j.val).2) = 0 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hx := congrArg (fun z : ℝ => z * w.1) hs
  have hy := congrArg (fun z : ℝ => z * w.2) hs
  simp [Fin.sum_univ_succ, gridDot, pageDirection, hiddenDirection]
  constructor <;> nlinarith

/-- The four-grid potential tilted by a target page point. -/
@[expose] noncomputable def multigridPotential (γ : Fin 4 → ℝ)
    (z w : ℝ × ℝ) : ℝ :=
  (∑ j : Fin 4, gridPotential (gridDot j w - γ j)) - (w.1 * z.1 + w.2 * z.2)

theorem multigridPotential_continuous (γ : Fin 4 → ℝ) (z : ℝ × ℝ) :
    Continuous (multigridPotential γ z) := by
  unfold multigridPotential gridDot
  fun_prop

/-- A coercive bound independent of any differentiability of the grid
potential. -/
theorem multigridPotential_lower (γ : Fin 4 → ℝ) (z w : ℝ × ℝ) :
    (w.1 ^ 2 + w.2 ^ 2) / 8 -
      ((∑ j : Fin 4, (γ j) ^ 2) / 4 + 1 + 2 * (z.1 ^ 2 + z.2 ^ 2))
      ≤ multigridPotential γ z w := by
  have h0 := gridPotential_quadratic_lower (gridDot 0 w - γ 0)
  have h1 := gridPotential_quadratic_lower (gridDot 1 w - γ 1)
  have h2 := gridPotential_quadratic_lower (gridDot 2 w - γ 2)
  have h3 := gridPotential_quadratic_lower (gridDot 3 w - γ 3)
  have a0 := sq_nonneg (gridDot 0 w - γ 0 + 1)
  have a1 := sq_nonneg (gridDot 1 w - γ 1 + 1)
  have a2 := sq_nonneg (gridDot 2 w - γ 2 + 1)
  have a3 := sq_nonneg (gridDot 3 w - γ 3 + 1)
  have b0 := sq_nonneg (gridDot 0 w - 2 * γ 0)
  have b1 := sq_nonneg (gridDot 1 w - 2 * γ 1)
  have b2 := sq_nonneg (gridDot 2 w - 2 * γ 2)
  have b3 := sq_nonneg (gridDot 3 w - 2 * γ 3)
  have cx := sq_nonneg (w.1 - 4 * z.1)
  have cy := sq_nonneg (w.2 - 4 * z.2)
  have hframe := gridDot_sq_sum w
  norm_num [Fin.sum_univ_succ] at hframe
  unfold multigridPotential
  norm_num [Fin.sum_univ_succ]
  nlinarith

/-- Every tilted multigrid potential has a global minimizer. -/
theorem multigridPotential_exists_minimizer (γ : Fin 4 → ℝ) (z : ℝ × ℝ) :
    ∃ w, ∀ w', multigridPotential γ z w ≤ multigridPotential γ z w' := by
  let C : ℝ := (∑ j : Fin 4, (γ j) ^ 2) / 4 + 1 + 2 * (z.1 ^ 2 + z.2 ^ 2)
  have hC : 0 ≤ C := by
    dsimp [C]
    have hs : 0 ≤ ∑ j : Fin 4, (γ j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  let M := 8 * (|multigridPotential γ z (0, 0)| + C + 1)
  have hM : 0 < M := by
    dsimp [M]
    have := abs_nonneg (multigridPotential γ z (0, 0))
    linarith
  let box : Set (ℝ × ℝ) := Icc (-M) M ×ˢ Icc (-M) M
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hnonempty : box.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    simp [box, hM.le]
  obtain ⟨w, hw, hmin⟩ := hbox.exists_isMinOn hnonempty
    (multigridPotential_continuous γ z).continuousOn
  have hzero : (0, 0) ∈ box := by simp [box, hM.le]
  have hw0 := hmin hzero
  change multigridPotential γ z w ≤ multigridPotential γ z (0, 0) at hw0
  refine ⟨w, ?_⟩
  intro v
  by_cases hv : v ∈ box
  · exact hmin hv
  · have houtside : v.1 < -M ∨ M < v.1 ∨ v.2 < -M ∨ M < v.2 := by
      by_contra hn
      push Not at hn
      apply hv
      exact ⟨⟨hn.1, hn.2.1⟩, ⟨hn.2.2.1, hn.2.2.2⟩⟩
    have hvbound := multigridPotential_lower γ z v
    change (v.1 ^ 2 + v.2 ^ 2) / 8 - C ≤ _ at hvbound
    have hMlarge : 8 ≤ M := by
      dsimp [M]
      have := abs_nonneg (multigridPotential γ z (0, 0))
      linarith
    have hMdom : multigridPotential γ z (0, 0) + C + 1 ≤ M / 8 := by
      dsimp [M]
      have := le_abs_self (multigridPotential γ z (0, 0))
      linarith
    have hM2 : 8 * (multigridPotential γ z (0, 0) + C + 1) ≤ M ^ 2 := by
      nlinarith
    have hx := sq_nonneg v.1
    have hy := sq_nonneg v.2
    rcases houtside with h | h | h | h
    · have hsq : M ^ 2 ≤ v.1 ^ 2 := by nlinarith
      linarith
    · have hsq : M ^ 2 ≤ v.1 ^ 2 := by nlinarith
      linarith
    · have hsq : M ^ 2 ≤ v.2 ^ 2 := by nlinarith
      linarith
    · have hsq : M ^ 2 ≤ v.2 ^ 2 := by nlinarith
      linarith

end Tessella.Exact.AmmannBeenkerWindow
