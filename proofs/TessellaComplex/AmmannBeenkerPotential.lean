module

public import TessellaComplex.AmmannBeenkerFaceDomain
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-! A piecewise-affine potential for the Ammann–Beenker multigrid. -/

public section

namespace TessellaExact.AmmannBeenkerWindow

open Filter Set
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

/-- Continuous piecewise-linear function whose slope on `(n - 1, n)` is `n`. -/
@[expose] noncomputable def gridPotential (s : ℝ) : ℝ :=
  let m := (Int.floor s : ℝ)
  (m + 1) * s - m * (m + 1) / 2

theorem gridPotential_eq_on_interval (n : ℤ) (s : ℝ)
    (hlo : (n : ℝ) - 1 ≤ s) (hhi : s ≤ n) :
    gridPotential s = (n : ℝ) * s - (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  by_cases he : s = (n : ℝ)
  · subst s
    simp [gridPotential]
    ring
  · have hlo' : ((n - 1 : ℤ) : ℝ) ≤ s := by push_cast; linarith
    have hlt : s < (n : ℝ) := lt_of_le_of_ne hhi he
    have hhi' : s < ((n - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
    have hf : Int.floor s = n - 1 := Int.floor_eq_iff.mpr ⟨hlo', hhi'⟩
    simp [gridPotential, hf]
    ring

theorem gridPotential_quadratic_lower (s : ℝ) :
    (s ^ 2 + s) / 2 ≤ gridPotential s := by
  let m := (Int.floor s : ℝ)
  have hlo : m ≤ s := Int.floor_le s
  have hhi : s ≤ m + 1 := (Int.lt_floor_add_one s).le
  have hp := mul_nonneg (show 0 ≤ s - m by linarith)
    (show 0 ≤ m + 1 - s by linarith)
  change (s ^ 2 + s) / 2 ≤ (m + 1) * s - m * (m + 1) / 2
  nlinarith

/-- On each pair of adjacent cells the potential is the maximum of their
two affine pieces. -/
theorem gridPotential_eq_max (n : ℤ) (s : ℝ)
    (hlo : (n : ℝ) - 1 ≤ s) (hhi : s ≤ (n : ℝ) + 1) :
    gridPotential s =
      max ((n : ℝ) * s - (n : ℝ) * ((n : ℝ) - 1) / 2)
        (((n : ℝ) + 1) * s - (n : ℝ) * ((n : ℝ) + 1) / 2) := by
  by_cases h : s ≤ (n : ℝ)
  · rw [gridPotential_eq_on_interval n s hlo h]
    apply (max_eq_left ?_).symm
    linarith
  · have hnlo : ((n + 1 : ℤ) : ℝ) - 1 ≤ s := by push_cast; linarith
    have hnhi : s ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
    rw [gridPotential_eq_on_interval (n + 1) s hnlo hnhi]
    push_cast
    rw [max_eq_right (by linarith)]
    ring

@[fun_prop] theorem gridPotential_continuous : Continuous gridPotential := by
  rw [continuous_iff_continuousAt]
  intro s
  let n := Int.floor s
  let f : ℝ → ℝ := fun t =>
    max ((n : ℝ) * t - (n : ℝ) * ((n : ℝ) - 1) / 2)
      (((n : ℝ) + 1) * t - (n : ℝ) * ((n : ℝ) + 1) / 2)
  have hf : ContinuousAt f s := by dsimp [f]; fun_prop
  apply hf.congr
  have hlo : (n : ℝ) - 1 < s := by
    have h := Int.floor_le s
    change (n : ℝ) ≤ s at h
    linarith
  have hhi : s < (n : ℝ) + 1 := Int.lt_floor_add_one s
  filter_upwards [Ioo_mem_nhds hlo hhi] with t ht
  exact (gridPotential_eq_max n t ht.1.le ht.2.le).symm

/-- Local directional formula inside one grid cell. -/
theorem gridPotential_step_inside (n : ℤ) (s h : ℝ)
    (hlo : (n : ℝ) - 1 < s) (hhi : s < n) :
    ∃ δ > 0, ∀ τ, 0 < τ → τ < δ →
      gridPotential (s + τ * h) = gridPotential s + τ * ((n : ℝ) * h) := by
  have hc : ContinuousAt (fun τ : ℝ => s + τ * h) 0 := by fun_prop
  have ht : Tendsto (fun τ : ℝ => s + τ * h) (𝓝 0) (𝓝 s) := by
    change Tendsto (fun τ : ℝ => s + τ * h) (𝓝 0) (𝓝 (s + 0 * h)) at hc
    simpa using hc
  have he := ht.eventually (Ioo_mem_nhds hlo hhi)
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, ?_⟩
  intro τ hτ hτδ
  have hd : dist τ 0 < δ := by simpa [Real.dist_eq, abs_of_pos hτ] using hτδ
  have hs := he hd
  rw [gridPotential_eq_on_interval n _ hs.1.le hs.2.le,
    gridPotential_eq_on_interval n s hlo.le hhi.le]
  ring

/-- Local directional formula at a grid line, with the appropriate
one-sided slope. -/
theorem gridPotential_step_integer (n : ℤ) (h : ℝ) :
    ∃ δ > 0, ∀ τ, 0 < τ → τ < δ →
      gridPotential ((n : ℝ) + τ * h) =
        gridPotential (n : ℝ) + τ * ((n : ℝ) * h + max 0 h) := by
  have hc : ContinuousAt (fun τ : ℝ => (n : ℝ) + τ * h) 0 := by fun_prop
  have ht : Tendsto (fun τ : ℝ => (n : ℝ) + τ * h) (𝓝 0) (𝓝 (n : ℝ)) := by
    change Tendsto (fun τ : ℝ => (n : ℝ) + τ * h) (𝓝 0)
      (𝓝 ((n : ℝ) + 0 * h)) at hc
    simpa using hc
  have he := ht.eventually (Ioo_mem_nhds (show (n : ℝ) - 1 < n by linarith)
    (show (n : ℝ) < n + 1 by linarith))
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, ?_⟩
  intro τ hτ hτδ
  have hd : dist τ 0 < δ := by simpa [Real.dist_eq, abs_of_pos hτ] using hτδ
  have hs := he hd
  rw [gridPotential_eq_max n _ hs.1.le hs.2.le,
    gridPotential_eq_on_interval n (n : ℝ) (by linarith) le_rfl]
  by_cases hh : 0 ≤ h
  · rw [max_eq_right hh, max_eq_right (by nlinarith [mul_nonneg hτ.le hh])]
    ring
  · have hh' : h ≤ 0 := le_of_not_ge hh
    rw [max_eq_left hh', max_eq_left (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hτ.le hh'])]
    ring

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

end TessellaExact.AmmannBeenkerWindow
