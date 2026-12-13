module

public import TessellaComplex.AmmannBeenkerWindow

/-! Finite-set stability of the exact window's infinitesimal tie-break. -/

public section

namespace TessellaExact.AmmannBeenkerWindow

open Filter
open scoped Topology

private theorem positive_real_iff (m : Q2) (tie : Bool) :
    positiveWithTie m tie = true ↔
      0 < (m.a : ℝ) + m.b * Real.sqrt 2 ∨
        ((m.a : ℝ) + m.b * Real.sqrt 2 = 0 ∧ tie = true) := by
  by_cases hz : (m.a : ℝ) + m.b * Real.sqrt 2 = 0
  · have hc := (sqrt2_eq_zero_iff m.a m.b).mp hz
    simp [positiveWithTie, hc.1, hc.2]
  · rw [positiveWithTie_iff m tie hz]
    simp [hz]

private noncomputable def pushPairs (n shift : Zeta8) : List (ℝ × ℝ) :=
  ((margins n shift).zip
    [2, -2, -3 * Real.sqrt 2, 3 * Real.sqrt 2, 4, -4, -Real.sqrt 2, Real.sqrt 2]).map
      (fun (m, d) => ((m.a : ℝ) + m.b * Real.sqrt 2, d))

/-- Real strip margins for a scaled lattice point in the window. -/
@[expose] noncomputable def realMargins (m0 m1 m2 m3 : ℝ) : List ℝ :=
  [-2 * m2 + 20000 + (m1 + m3) * Real.sqrt 2,
    2 * m2 + (20000 - m1 - m3) * Real.sqrt 2,
    -2 * m3 + 20000 + (-m0 + m2 + 10000) * Real.sqrt 2,
    2 * m3 + (10000 + m0 - m2) * Real.sqrt 2,
    2 * m0 + (-m1 + m3 + 10000) * Real.sqrt 2,
    20000 - 2 * m0 + (10000 + m1 - m3) * Real.sqrt 2,
    2 * m1 + (-m0 - m2 + 20000) * Real.sqrt 2,
    20000 - 2 * m1 + (m0 + m2) * Real.sqrt 2]

private theorem pushPairs_realMargins (n shift : Zeta8) (ε : ℝ) :
    (pushPairs n shift).map (fun p => p.1 + ε * p.2) =
      realMargins ((shifted n shift).c0 + 2 * ε) (shifted n shift).c1
        ((shifted n shift).c2 - ε) (shifted n shift).c3 := by
  simp [pushPairs, realMargins, margins]
  ring_nf
  simp

private theorem accepted_iff_push_sign (n shift : Zeta8) :
    accepted n shift = true ↔
      ∀ p ∈ pushPairs n shift, 0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2) := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have hn : ¬ Real.sqrt 2 < 0 := not_lt_of_ge hp.le
  have hn3 : ¬ 3 * Real.sqrt 2 < 0 := by nlinarith
  simp [accepted, pushPairs, margins, positive_real_iff, hp, hn, hn3, and_assoc]; norm_num

private theorem scalar_tie_stable (v d : ℝ) :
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

private theorem finite_tie_stable (xs : List (ℝ × ℝ)) :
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

/-- One sufficiently small positive push works for all points in a finite set.
The push `(2, 0, -1, 0)` has hidden-space direction `(2, 1)`. -/
theorem acceptedTieBreak_stable (points : List Zeta8) (shift : Zeta8) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → ∀ n ∈ points,
      (accepted n shift = true ↔
        ∀ v ∈ realMargins ((shifted n shift).c0 + 2 * ε) (shifted n shift).c1
          ((shifted n shift).c2 - ε) (shifted n shift).c3, 0 < v) := by
  obtain ⟨δ, hδ, hs⟩ := finite_tie_stable (points.flatMap (fun n => pushPairs n shift))
  refine ⟨δ, hδ, ?_⟩
  intro ε he hd n hn
  rw [← pushPairs_realMargins n shift ε, List.forall_mem_map]
  rw [accepted_iff_push_sign]
  constructor <;> intro hall p hp
  · exact (hs ε he hd p (List.mem_flatMap.mpr ⟨n, hn, hp⟩)).mpr (hall p hp)
  · exact (hs ε he hd p (List.mem_flatMap.mpr ⟨n, hn, hp⟩)).mp (hall p hp)

end TessellaExact.AmmannBeenkerWindow
