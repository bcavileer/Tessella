module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-! Finite stability of affine strict inequalities with infinitesimal tie-breaking. -/

public section

namespace Tessella.Proofs.WindowTie

open Filter
open scoped Topology

theorem scalar_tie_stable (v d : ℝ) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      (0 < v + ε * d ↔ 0 < v ∨ (v = 0 ∧ 0 < d)) := by
  by_cases hv : v = 0
  · refine ⟨1, by norm_num, ?_⟩
    intro ε he _
    subst v
    simp only [zero_add, lt_self_iff_false, true_and, false_or]
    exact mul_pos_iff_of_pos_left he
  · have hc : ContinuousAt (fun ε : ℝ => v + ε * d) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have ht : Tendsto (fun ε : ℝ => v + ε * d) (𝓝 0) (𝓝 v) := by
      change Tendsto (fun ε : ℝ => v + ε * d) (𝓝 0) (𝓝 (v + 0 * d)) at hc
      simpa using hc
    by_cases hpos : 0 < v
    · have he := ht.eventually (eventually_gt_nhds hpos)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp he
      refine ⟨δ, hδ, ?_⟩
      intro ε he hsmall
      have hdist : dist ε 0 < δ := by simpa [Real.dist_eq, abs_of_pos he] using hsmall
      simp [hpos, hδ' hdist]
    · have hneg : v < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hv
      have he := ht.eventually (eventually_lt_nhds hneg)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp he
      refine ⟨δ, hδ, ?_⟩
      intro ε he hsmall
      have hdist : dist ε 0 < δ := by simpa [Real.dist_eq, abs_of_pos he] using hsmall
      have hnegative := hδ' hdist
      simp [hpos, hv, not_lt_of_ge hnegative.le]

theorem finite_tie_stable (xs : List (ℝ × ℝ)) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      ∀ p ∈ xs, (0 < p.1 + ε * p.2 ↔ 0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2)) := by
  induction xs with
  | nil => exact ⟨1, by norm_num, by simp⟩
  | cons p xs ih =>
      obtain ⟨δ₁, h₁, hs₁⟩ := scalar_tie_stable p.1 p.2
      obtain ⟨δ₂, h₂, hs₂⟩ := ih
      refine ⟨min δ₁ δ₂, lt_min h₁ h₂, ?_⟩
      intro ε he hd x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hs₁ ε he (lt_of_lt_of_le hd (min_le_left _ _))
      · exact hs₂ ε he (lt_of_lt_of_le hd (min_le_right _ _)) x hx

end Tessella.Proofs.WindowTie
