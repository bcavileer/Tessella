module

public import Tessella.Proofs.Tilings.Penrose.CutAndProject.Geometry
public import Tessella.Proofs.Core.CutAndProject.WindowTie

/-! Stability of the five-dimensional exact window under its fixed tie-push. -/

public section

namespace Tessella.Exact.PenroseWindow

@[expose] noncomputable def realMargins (n shift : Grid5) (ε : ℝ) : List ℝ :=
  (marginPairs n shift).map fun p => p.1.toReal + ε * p.2.toReal

theorem realMargins_iff_bounds (n shift : Grid5) (ε : ℝ) :
    (∀ v ∈ realMargins n shift ε, 0 < v) ↔
      ∀ p ∈ facePairs,
        10000 * (facetLower p.1 p.2).toReal <
          (facetDot p.1 p.2 (shifted n shift)).toReal +
            ε * (facetDot p.1 p.2 tieDirection).toReal ∧
        (facetDot p.1 p.2 (shifted n shift)).toReal +
            ε * (facetDot p.1 p.2 tieDirection).toReal <
          10000 * (facetUpper p.1 p.2).toReal := by
  constructor
  · intro h p hp
    have h1 := h _ (List.mem_map.mpr
      ⟨(QuadraticInt.sub (facetDot p.1 p.2 (shifted n shift))
          (QuadraticInt.scale (facetLower p.1 p.2) 10000),
        facetDot p.1 p.2 tieDirection),
        List.mem_flatMap.mpr ⟨p, hp, by simp⟩, rfl⟩)
    have h2 := h _ (List.mem_map.mpr
      ⟨(QuadraticInt.sub (QuadraticInt.scale (facetUpper p.1 p.2) 10000)
          (facetDot p.1 p.2 (shifted n shift)),
        QuadraticInt.neg (facetDot p.1 p.2 tieDirection)),
        List.mem_flatMap.mpr ⟨p, hp, by simp⟩, rfl⟩)
    change 0 < (QuadraticInt.sub (facetDot p.1 p.2 (shifted n shift))
      (QuadraticInt.scale (facetLower p.1 p.2) 10000)).toReal +
      ε * (facetDot p.1 p.2 tieDirection).toReal at h1
    change 0 < (QuadraticInt.sub (QuadraticInt.scale (facetUpper p.1 p.2) 10000)
      (facetDot p.1 p.2 (shifted n shift))).toReal +
      ε * (QuadraticInt.neg (facetDot p.1 p.2 tieDirection)).toReal at h2
    simp only [QuadraticInt.toReal_sub, QuadraticInt.toReal_scale,
      QuadraticInt.toReal_neg, Int.cast_ofNat] at h1 h2
    constructor <;> linarith
  · intro h v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
    have hb := h p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals
      dsimp
      simp only [QuadraticInt.toReal_sub, QuadraticInt.toReal_scale,
        QuadraticInt.toReal_neg, Int.cast_ofNat]
      linarith

theorem accepted_iff_push_sign (n shift : Grid5) :
    accepted n shift = true ↔
      ∀ p ∈ marginPairs n shift,
        0 < p.1.toReal ∨ p.1.toReal = 0 ∧ 0 < p.2.toReal := by
  simp [accepted, positiveWithTie_iff]

/-- The same positive push resolves all exact facet comparisons in a finite set. -/
theorem acceptedTieBreak_stable (points : List Grid5) (shift : Grid5) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → ∀ n ∈ points,
      (accepted n shift = true ↔ ∀ v ∈ realMargins n shift ε, 0 < v) := by
  obtain ⟨δ, hδ, hs⟩ := Tessella.Proofs.WindowTie.finite_tie_stable
    (points.flatMap fun n => (marginPairs n shift).map fun p =>
      (p.1.toReal, p.2.toReal))
  refine ⟨δ, hδ, ?_⟩
  intro ε he hd n hn
  rw [accepted_iff_push_sign]
  simp only [realMargins, List.forall_mem_map]
  have hstable (p : Q5 × Q5) (hp : p ∈ marginPairs n shift) :
      0 < p.1.toReal + ε * p.2.toReal ↔
        0 < p.1.toReal ∨ p.1.toReal = 0 ∧ 0 < p.2.toReal :=
    hs ε he hd _ (List.mem_flatMap.mpr
      ⟨n, hn, List.mem_map.mpr ⟨p, hp, rfl⟩⟩)
  exact forall_congr' fun p => forall_congr' fun hp => (hstable p hp).symm

/-- Strict facets force the diagonal layer between the two window tips.
The push does not alter this layer because its five coordinates sum to zero. -/
theorem strictMargins_layer_bounds (n shift : Grid5) (ε : ℝ)
    (h : ∀ v ∈ realMargins n shift ε, 0 < v) :
    0 < 10000 * (layer n : ℝ) + layer shift ∧
      10000 * (layer n : ℝ) + layer shift < 50000 := by
  have hb := (realMargins_iff_bounds n shift ε).mp h
  have h02 := hb (0, 2) (by simp [facePairs])
  have h13 := hb (1, 3) (by simp [facePairs])
  have h24 := hb (2, 4) (by simp [facePairs])
  have h03 := hb (0, 3) (by simp [facePairs])
  have h14 := hb (1, 4) (by simp [facePairs])
  norm_num [facetDot, facetLower, facetUpper, facetCoefficient, sineRatio,
    List.finRange, QuadraticInt.isNonneg, QuadraticInt.add, QuadraticInt.sub,
    QuadraticInt.scale, QuadraticInt.zero, QuadraticInt.toReal,
    shifted, tieDirection, Grid5.ofFn, Grid5.get] at h02 h13 h24 h03 h14
  norm_num [layer, Grid5.get, Int.cast_add]
  constructor <;> nlinarith

/-- Classic zero-sum shifts restrict accepted vertices to four non-tip layers. -/
theorem four_pentagonal_layers (n shift : Grid5) (hs : layer shift = 0)
    (h : accepted n shift = true) : 1 ≤ layer n ∧ layer n ≤ 4 := by
  obtain ⟨δ, hδ, hstable⟩ := acceptedTieBreak_stable [n] shift
  have he : 0 < δ / 2 := by linarith
  have hed : δ / 2 < δ := by linarith
  have hw := (hstable (δ / 2) he hed n (by simp)).mp h
  have hb := strictMargins_layer_bounds n shift (δ / 2) hw
  simp only [hs, Int.cast_zero, add_zero] at hb
  have hlo : (0 : ℝ) < layer n := by linarith [hb.1]
  have hhi : (layer n : ℝ) < 5 := by linarith [hb.2]
  have hlo' : 0 < layer n := by exact_mod_cast hlo
  have hhi' : layer n < 5 := by exact_mod_cast hhi
  omega

end Tessella.Exact.PenroseWindow
