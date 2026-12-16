module

public import Tessella.Proofs.Tilings.AmmannBeenker.Window
public import Tessella.Proofs.Core.CutAndProject.WindowTie

/-! Finite-set stability of the exact window's infinitesimal tie-break. -/

public section

namespace Tessella.Exact.AmmannBeenkerWindow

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

/-- One sufficiently small positive push works for all points in a finite set.
The push {lean}`(2, 0, -1, 0)` has hidden-space direction {lean}`(2, 1)`. -/
theorem acceptedTieBreak_stable (points : List Zeta8) (shift : Zeta8) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → ∀ n ∈ points,
      (accepted n shift = true ↔
        ∀ v ∈ realMargins ((shifted n shift).c0 + 2 * ε) (shifted n shift).c1
          ((shifted n shift).c2 - ε) (shifted n shift).c3, 0 < v) := by
  obtain ⟨δ, hδ, hs⟩ := Tessella.Proofs.WindowTie.finite_tie_stable
    (points.flatMap (fun n => pushPairs n shift))
  refine ⟨δ, hδ, ?_⟩
  intro ε he hd n hn
  rw [← pushPairs_realMargins n shift ε, List.forall_mem_map]
  rw [accepted_iff_push_sign]
  constructor <;> intro hall p hp
  · exact (hs ε he hd p (List.mem_flatMap.mpr ⟨n, hn, hp⟩)).mpr (hall p hp)
  · exact (hs ε he hd p (List.mem_flatMap.mpr ⟨n, hn, hp⟩)).mp (hall p hp)

end Tessella.Exact.AmmannBeenkerWindow
