module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared piecewise-linear multigrid potential for cut-and-project tilings

Provides the continuous 1D potential {lit}`gridPotential` whose slope on {lit}`(n - 1, n)`
is {lit}`n`, along with its quadratic lower bound, local affine maximum formula, and
one-sided directional derivatives. Reused by both 4D Ammann–Beenker and 5D
Penrose cut-and-project plane-coverage proofs.
-/

public section

namespace Tessella.Proofs.CutAndProject

open Filter Set
open scoped Topology

/-- Continuous piecewise-linear function whose slope on {lit}`(n - 1, n)` is {lit}`n`. -/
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

end Tessella.Proofs.CutAndProject
