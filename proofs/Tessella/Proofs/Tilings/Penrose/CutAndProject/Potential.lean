module

public import Tessella.Proofs.Tilings.Penrose.CutAndProject.FaceDomain
public import Tessella.Proofs.Core.CutAndProject.Potential

/-! Coercivity of the five-direction multigrid potential. -/

public section

namespace Tessella.Exact.PenroseWindow

open Set
open scoped BigOperators

@[expose] noncomputable def gridDot (j : Fin 5) (w : ℝ × ℝ) : ℝ :=
  pageEmbed w j

/-- Reuse the same continuous one-dimensional potential as Ammann–Beenker. -/
@[expose] noncomputable def multigridPotential (γ : Fin 5 → ℝ)
    (z w : ℝ × ℝ) : ℝ :=
  (∑ j, Tessella.Proofs.CutAndProject.gridPotential (gridDot j w - γ j)) -
    (w.1 * z.1 + w.2 * z.2)

theorem multigridPotential_continuous (γ : Fin 5 → ℝ) (z : ℝ × ℝ) :
    Continuous (multigridPotential γ z) := by
  unfold multigridPotential gridDot pageEmbed
  fun_prop

theorem multigridPotential_lower (γ : Fin 5 → ℝ) (z w : ℝ × ℝ) :
    (w.1 ^ 2 + w.2 ^ 2) / 8 -
      ((∑ j, (γ j) ^ 2) / 4 + 2 + 2 * (z.1 ^ 2 + z.2 ^ 2)) ≤
      multigridPotential γ z w := by
  have h (j : Fin 5) : gridDot j w ^ 2 / 8 - γ j ^ 2 / 4 - 1 / 4 ≤
      Tessella.Proofs.CutAndProject.gridPotential (gridDot j w - γ j) := by
    have h := Tessella.Proofs.CutAndProject.gridPotential_quadratic_lower (gridDot j w - γ j)
    nlinarith [sq_nonneg (gridDot j w - γ j + 1),
      sq_nonneg (gridDot j w - 2 * γ j)]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => h j)
  have hframe := gridDot_sq_sum w
  change (∑ j, gridDot j w ^ 2) = (5 / 2) * (w.1 ^ 2 + w.2 ^ 2) at hframe
  simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hframe] at hsum
  unfold multigridPotential
  nlinarith [sq_nonneg (w.1 - 4 * z.1), sq_nonneg (w.2 - 4 * z.2),
    sq_nonneg w.1, sq_nonneg w.2]

theorem multigridPotential_exists_minimizer (γ : Fin 5 → ℝ) (z : ℝ × ℝ) :
    ∃ w, ∀ v, multigridPotential γ z w ≤ multigridPotential γ z v := by
  let C : ℝ := (∑ j, γ j ^ 2) / 4 + 2 + 2 * (z.1 ^ 2 + z.2 ^ 2)
  have hC : 0 ≤ C := by
    dsimp [C]
    have hs : 0 ≤ ∑ j, γ j ^ 2 :=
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
      exact hv ⟨⟨hn.1, hn.2.1⟩, ⟨hn.2.2.1, hn.2.2.2⟩⟩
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

end Tessella.Exact.PenroseWindow
