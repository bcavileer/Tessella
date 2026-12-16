module

public import Tessella.Proofs.Core.Geometry.Polygon
public import Tessella.Proofs.Tilings.Periodic.TruncatedSquare
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.RCLike.Real


/-!
# Tessella.Proofs.Tilings.Periodic.TruncatedSquareCover

* **Assurance tier:** Exact model (Mathlib proof).
* **Proof boundary:** Proves properties of the exact mathematical model under standard axioms; does not verify host {name}`Float` pruning or rendering.
-/

public section

namespace Tessella.Proofs.TruncatedSquare

open Tessella.Exact Tessella.Exact.PeriodicSpec

/-- Octagon vertices in the exact cyclic order used by the renderer. -/
@[expose] def octagon (a c : ℝ) : ℕ → ℝ × ℝ
  | 0 => (c, 0)
  | 1 => (a - c, 0)
  | 2 => (a, c)
  | 3 => (a, a - c)
  | 4 => (a - c, a)
  | 5 => (c, a)
  | 6 => (0, a - c)
  | _ => (0, c)

/-- Diamond vertices in the exact cyclic order used by the renderer. -/
@[expose] def diamond (c : ℝ) : ℕ → ℝ × ℝ
  | 0 => (c, 0)
  | 1 => (0, c)
  | 2 => (-c, 0)
  | _ => (0, -c)

/-- Cyclic real-plane vertex list obtained from the renderer's {name}`vertex`. -/
@[expose] noncomputable def planeVertex (a c : ℝ) (t : Fin 2) (k : ℕ) :
    ℝ × ℝ :=
  Complex.equivRealProd
    (vertex a c t ⟨k % sides t, Nat.mod_lt _ (by fin_cases t <;> decide)⟩)

/-- The left-half-plane intersection for the cut octagon and diamond. -/
@[expose] def tileRegion (a c : ℝ) : Fin 2 → Set (ℝ × ℝ)
  | 0 => polygonRegion (octagon a c) 8
  | 1 => polygonRegion (diamond c) 4

/-- Square lattice basis of the parameterized truncated-square cell. -/
abbrev latticeU (a : ℝ) : ℝ × ℝ := (a, 0)

abbrev latticeV (a : ℝ) : ℝ × ℝ := (0, a)

/-- The table used by the half-plane proof is exactly the renderer's vertex
list, index by index, with no change of order or coordinates. -/
theorem octagon_vertex_eq (a c : ℝ) (e : Fin 8) :
    octagon a c e.val =
      Complex.equivRealProd
        (vertex a c 0 ⟨e.val, by simp [sides]⟩) := by
  fin_cases e <;> simp [octagon, vertex, sides, Fin.isValue]

theorem diamond_vertex_eq (a c : ℝ) (e : Fin 4) :
    diamond c e.val =
      Complex.equivRealProd
        (vertex a c 1 ⟨e.val, by simp [sides]⟩) := by
  fin_cases e <;> simp [diamond, vertex, sides, Fin.isValue]

theorem tileRegion_eq_vertexRegion (a c : ℝ) (t : Fin 2) :
    tileRegion a c t = polygonRegion (planeVertex a c t) (sides t) := by
  fin_cases t
  · apply polygonRegion_congr
    intro i hi
    simpa [planeVertex, sides, Nat.mod_eq_of_lt hi] using
      (octagon_vertex_eq a c ⟨i, hi⟩)
  · apply polygonRegion_congr
    intro i hi
    simpa [planeVertex, sides, Nat.mod_eq_of_lt hi] using
      (diamond_vertex_eq a c ⟨i, hi⟩)

theorem mem_octagonRegion_iff (a c : ℝ) (hc : 0 < c) (hcut : 2 * c < a)
    (p : ℝ × ℝ) :
    p ∈ polygonRegion (octagon a c) 8 ↔
      (0 ≤ p.2 ∧ p.1 - p.2 ≤ a - c ∧ p.1 ≤ a ∧ p.1 + p.2 ≤ 2 * a - c) ∧
      (p.2 ≤ a ∧ p.2 - p.1 ≤ a - c ∧ 0 ≤ p.1 ∧ c ≤ p.1 + p.2) := by
  have hw : 0 < a - 2 * c := by linarith
  simp only [polygonRegion, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    have h4 := h 4 (by norm_num)
    have h5 := h 5 (by norm_num)
    have h6 := h 6 (by norm_num)
    have h7 := h 7 (by norm_num)
    simp only [octagon, parallelogramDet, Prod.fst_sub, Prod.snd_sub,
      Nat.reduceAdd, Nat.reduceMod] at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4, h5, h6, h7⟩ i hi
    interval_cases i <;>
      simp only [octagon, parallelogramDet, Prod.fst_sub, Prod.snd_sub,
        Nat.reduceAdd, Nat.reduceMod] <;>
      nlinarith

theorem mem_diamondRegion_iff (c : ℝ) (hc : 0 < c) (p : ℝ × ℝ) :
    p ∈ polygonRegion (diamond c) 4 ↔
      p.1 + p.2 ≤ c ∧ p.2 - p.1 ≤ c ∧ -c ≤ p.1 + p.2 ∧ p.1 - p.2 ≤ c := by
  simp only [polygonRegion, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    simp only [diamond, parallelogramDet, Prod.fst_sub, Prod.snd_sub,
      Nat.reduceAdd, Nat.reduceMod] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h0, h1, h2, h3⟩ i hi
    interval_cases i <;>
      simp only [diamond, parallelogramDet, Prod.fst_sub, Prod.snd_sub,
        Nat.reduceAdd, Nat.reduceMod] <;>
      nlinarith

theorem squareBasis_det_ne (a : ℝ) (ha : 0 < a) :
    parallelogramDet (latticeU a) (latticeV a) ≠ 0 := by
  simp only [parallelogramDet]
  nlinarith [mul_pos ha ha]

theorem mem_squareCell_iff (a : ℝ) (ha : 0 < a)
    (hdet : parallelogramDet (latticeU a) (latticeV a) ≠ 0) (p : ℝ × ℝ) :
    p ∈ latticeParallelogram (latticeU a) (latticeV a) hdet ↔
      0 ≤ p.1 ∧ p.1 ≤ a ∧ 0 ≤ p.2 ∧ p.2 ≤ a := by
  have haa : 0 < a * a := mul_pos ha ha
  rw [mem_latticeParallelogram_iff]
  simp only [parallelogramCoordinates, parallelogramDet, mul_zero, sub_zero,
    zero_mul]
  rw [le_div_iff₀ haa, div_le_iff₀ haa, le_div_iff₀ haa, div_le_iff₀ haa]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem latticeShift_square (a : ℝ) (kl : ℤ × ℤ) :
    latticeShift (latticeU a) (latticeV a) kl =
      ((kl.1 : ℝ) * a, (kl.2 : ℝ) * a) := by
  apply Prod.ext <;> simp [latticeShift]

theorem mem_translate_square_iff (a : ℝ) (kl : ℤ × ℤ)
    (region : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    q ∈ translateRegion (latticeShift (latticeU a) (latticeV a) kl) region ↔
      (q.1 - (kl.1 : ℝ) * a, q.2 - (kl.2 : ℝ) * a) ∈ region := by
  rw [mem_translateRegion_iff, latticeShift_square]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by apply Prod.ext <;> simp⟩

/-- The four corner diamonds and central octagon cover the fundamental cell. -/
theorem cell_cover (a c : ℝ) (hc : 0 < c) (hcut : 2 * c < a)
    (hdet : parallelogramDet (latticeU a) (latticeV a) ≠ 0)
    (x : ℝ × ℝ)
    (hx : x ∈ latticeParallelogram (latticeU a) (latticeV a) hdet) :
    ∃ ki : (ℤ × ℤ) × Fin 2,
      x ∈ fundamentalCellCopies (latticeU a) (latticeV a)
        (tileRegion a c) ki := by
  have ha : 0 < a := by linarith
  obtain ⟨hx0, hx1, hy0, hy1⟩ := (mem_squareCell_iff a ha hdet x).mp hx
  have hdiamond (i j : ℤ)
      (h : (x.1 - (i : ℝ) * a, x.2 - (j : ℝ) * a) ∈
        polygonRegion (diamond c) 4) :
      ∃ ki : (ℤ × ℤ) × Fin 2,
        x ∈ fundamentalCellCopies (latticeU a) (latticeV a)
          (tileRegion a c) ki :=
    ⟨((i, j), 1), (mem_translate_square_iff a (i, j) _ x).mpr h⟩
  by_cases h00 : x.1 + x.2 ≤ c
  · apply hdiamond 0 0
    rw [mem_diamondRegion_iff c hc]
    norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  by_cases h10 : a - c ≤ x.1 - x.2
  · apply hdiamond 1 0
    rw [mem_diamondRegion_iff c hc]
    norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  by_cases h11 : 2 * a - c ≤ x.1 + x.2
  · apply hdiamond 1 1
    rw [mem_diamondRegion_iff c hc]
    norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  by_cases h01 : a - c ≤ x.2 - x.1
  · apply hdiamond 0 1
    rw [mem_diamondRegion_iff c hc]
    norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨((0, 0), 0), (mem_translate_square_iff a (0, 0) _ x).mpr ?_⟩
    change _ ∈ polygonRegion (octagon a c) 8
    rw [mem_octagonRegion_iff a c hc hcut]
    norm_num
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem octagon_octagon_disjoint (a c : ℝ) (hc : 0 < c)
    (hcut : 2 * c < a) (kl : ℤ × ℤ) (hkl : kl ≠ (0, 0)) :
    Disjoint (interior (polygonRegion (octagon a c) 8))
      (interior (translateRegion
        (latticeShift (latticeU a) (latticeV a) kl)
        (polygonRegion (octagon a c) 8))) := by
  have ha : 0 < a := by linarith
  obtain ⟨k, l⟩ := kl
  have hcases : 1 ≤ k ∨ k ≤ -1 ∨ 1 ≤ l ∨ l ≤ -1 := by
    by_contra h
    push Not at h
    apply hkl
    apply Prod.ext <;> simp <;> omega
  have hfirst := fun q hq => (mem_octagonRegion_iff a c hc hcut q).mp hq
  have hsecond := fun q hq => (mem_octagonRegion_iff a c hc hcut _).mp
    ((mem_translate_square_iff a (k, l) _ q).mp hq)
  rcases hcases with h | h | h | h
  · have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    refine disjoint_interior_of_linear_separation (-1) 0 (-a)
      (Or.inl (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).1.2.2.1]
    · have := (hsecond q hq).2.2.2.1
      simp only at this
      nlinarith
  · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast h
    refine disjoint_interior_of_linear_separation 1 0 0
      (Or.inl (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).2.2.2.1]
    · have := (hsecond q hq).1.2.2.1
      simp only at this
      nlinarith
  · have hl : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast h
    refine disjoint_interior_of_linear_separation 0 (-1) (-a)
      (Or.inr (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).2.1]
    · have := (hsecond q hq).1.1
      simp only at this
      nlinarith
  · have hl : (l : ℝ) ≤ -1 := by exact_mod_cast h
    refine disjoint_interior_of_linear_separation 0 1 0
      (Or.inr (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).1.1]
    · have := (hsecond q hq).2.1
      simp only at this
      nlinarith

theorem diamond_diamond_disjoint (a c : ℝ) (hc : 0 < c)
    (hcut : 2 * c < a) (kl : ℤ × ℤ) (hkl : kl ≠ (0, 0)) :
    Disjoint (interior (polygonRegion (diamond c) 4))
      (interior (translateRegion
        (latticeShift (latticeU a) (latticeV a) kl)
        (polygonRegion (diamond c) 4))) := by
  have ha : 0 < a := by linarith
  obtain ⟨k, l⟩ := kl
  have hcases : 1 ≤ k ∨ k ≤ -1 ∨ 1 ≤ l ∨ l ≤ -1 := by
    by_contra h
    push Not at h
    apply hkl
    apply Prod.ext <;> simp <;> omega
  have hfirst := fun q hq => (mem_diamondRegion_iff c hc q).mp hq
  have hsecond := fun q hq => (mem_diamondRegion_iff c hc _).mp
    ((mem_translate_square_iff a (k, l) _ q).mp hq)
  rcases hcases with h | h | h | h
  · have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    refine disjoint_interior_of_linear_separation (-1) 0 (-c)
      (Or.inl (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · obtain ⟨h0, h1, h2, h3⟩ := hfirst q hq
      linarith
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      simp only at h0 h1 h2 h3
      nlinarith
  · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast h
    refine disjoint_interior_of_linear_separation 1 0 (-c)
      (Or.inl (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · obtain ⟨h0, h1, h2, h3⟩ := hfirst q hq
      linarith
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      simp only at h0 h1 h2 h3
      nlinarith
  · have hl : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast h
    refine disjoint_interior_of_linear_separation 0 (-1) (-c)
      (Or.inr (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · obtain ⟨h0, h1, h2, h3⟩ := hfirst q hq
      linarith
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      simp only at h0 h1 h2 h3
      nlinarith
  · have hl : (l : ℝ) ≤ -1 := by exact_mod_cast h
    refine disjoint_interior_of_linear_separation 0 1 (-c)
      (Or.inr (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · obtain ⟨h0, h1, h2, h3⟩ := hfirst q hq
      linarith
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      simp only at h0 h1 h2 h3
      nlinarith

theorem octagon_diamond_disjoint (a c : ℝ) (hc : 0 < c)
    (hcut : 2 * c < a) (kl : ℤ × ℤ) :
    Disjoint (interior (polygonRegion (octagon a c) 8))
      (interior (translateRegion
        (latticeShift (latticeU a) (latticeV a) kl)
        (polygonRegion (diamond c) 4))) := by
  have ha : 0 < a := by linarith
  obtain ⟨k, l⟩ := kl
  have hfirst := fun q hq => (mem_octagonRegion_iff a c hc hcut q).mp hq
  have hsecond := fun q hq => (mem_diamondRegion_iff c hc _).mp
    ((mem_translate_square_iff a (k, l) _ q).mp hq)
  by_cases hk2 : 2 ≤ k
  · have hk : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    refine disjoint_interior_of_linear_separation (-1) 0 (-a)
      (Or.inl (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).1.2.2.1]
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      simp only at h0 h1 h2 h3
      nlinarith
  by_cases hk0 : k ≤ -1
  · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast hk0
    refine disjoint_interior_of_linear_separation 1 0 0
      (Or.inl (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).2.2.2.1]
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      simp only at h0 h1 h2 h3
      nlinarith
  by_cases hl2 : 2 ≤ l
  · have hl : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    refine disjoint_interior_of_linear_separation 0 (-1) (-a)
      (Or.inr (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).2.1]
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      simp only at h0 h1 h2 h3
      nlinarith
  by_cases hl0 : l ≤ -1
  · have hl : (l : ℝ) ≤ -1 := by exact_mod_cast hl0
    refine disjoint_interior_of_linear_separation 0 1 0
      (Or.inr (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).1.1]
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      simp only at h0 h1 h2 h3
      nlinarith
  have hk : k = 0 ∨ k = 1 := by omega
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
  · refine disjoint_interior_of_linear_separation 1 1 c
      (Or.inl (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).2.2.2.2]
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      norm_num at h0 h1 h2 h3
      linarith
  · refine disjoint_interior_of_linear_separation 1 (-1) (-(a - c))
      (Or.inl (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).2.2.1]
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      norm_num at h0 h1 h2 h3
      linarith
  · refine disjoint_interior_of_linear_separation (-1) 1 (-(a - c))
      (Or.inl (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).1.2.1]
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      norm_num at h0 h1 h2 h3
      linarith
  · refine disjoint_interior_of_linear_separation (-1) (-1) (-(2 * a - c))
      (Or.inl (by norm_num)) _ _ (fun q hq => ?_) (fun q hq => ?_)
    · linarith [(hfirst q hq).1.2.2.2]
    · obtain ⟨h0, h1, h2, h3⟩ := hsecond q hq
      norm_num at h0 h1 h2 h3
      linarith

theorem latticeShift_square_neg (a : ℝ) (kl : ℤ × ℤ) :
    latticeShift (latticeU a) (latticeV a) (-kl) =
      -latticeShift (latticeU a) (latticeV a) kl := by
  rw [latticeShift_square, latticeShift_square]
  apply Prod.ext <;> simp

theorem tiles_plane (a c : ℝ) (hc : 0 < c) (hcut : 2 * c < a) :
    CoversSpace
        (fundamentalCellCopies (latticeU a) (latticeV a) (tileRegion a c)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies (latticeU a) (latticeV a) (tileRegion a c)) := by
  have ha : 0 < a := by linarith
  have hdet := squareBasis_det_ne a ha
  have hcell := latticeParallelogram_translates_tile_plane
    (latticeU a) (latticeV a) hdet
  refine fundamentalCell_cover_lifts (latticeU a) (latticeV a)
    (latticeParallelogram (latticeU a) (latticeV a) hdet) (tileRegion a c)
    hcell.1 (cell_cover a c hc hcut hdet) ?_
  intro i j kl hne
  fin_cases i <;> fin_cases j
  · simpa only [tileRegion] using
      octagon_octagon_disjoint a c hc hcut kl (hne.resolve_right (by simp))
  · simpa only [tileRegion] using octagon_diamond_disjoint a c hc hcut kl
  · apply disjoint_interior_translateRegion_reverse
    rw [← latticeShift_square_neg]
    simpa only [tileRegion] using octagon_diamond_disjoint a c hc hcut (-kl)
  · simpa only [tileRegion] using
      diamond_diamond_disjoint a c hc hcut kl (hne.resolve_right (by simp))

theorem octagonRegion_eq_convexHull (a c : ℝ) (hc : 0 < c)
    (hcut : 2 * c < a) :
    polygonRegion (octagon a c) 8 =
      convexHull ℝ (Set.range fun e : Fin 8 => octagon a c e.val) := by
  have hw : 0 < a - 2 * c := by linarith
  apply polygonRegion_eq_convexHull _ _ (by norm_num)
  · intro j hj
    rw [mem_octagonRegion_iff a c hc hcut]
    interval_cases j <;> simp only [octagon] <;>
      (refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith)
  · intro k hk1 hk2
    have hk : k < 7 := by omega
    interval_cases k <;>
      simp only [octagon, parallelogramDet, Prod.fst_sub, Prod.snd_sub,
        Nat.reduceAdd] <;>
      nlinarith [mul_pos hc hw, mul_pos hc hc, mul_pos hw hw]

theorem diamondRegion_eq_convexHull (c : ℝ) (hc : 0 < c) :
    polygonRegion (diamond c) 4 =
      convexHull ℝ (Set.range fun e : Fin 4 => diamond c e.val) := by
  apply polygonRegion_eq_convexHull _ _ (by norm_num)
  · intro j hj
    rw [mem_diamondRegion_iff c hc]
    interval_cases j <;> simp only [diamond] <;>
      (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
  · intro k hk1 hk2
    have hk : k < 3 := by omega
    interval_cases k <;>
      simp only [diamond, parallelogramDet, Prod.fst_sub, Prod.snd_sub,
        Nat.reduceAdd] <;>
      nlinarith [mul_pos hc hc]

/-- Renderer vertex set for a base octagon, related to the coordinate table
by the same index, not merely by geometric coincidence. -/
noncomputable def tileVertexSet (a c : ℝ) (t : Fin 2) : Set (ℝ × ℝ) :=
  Set.range fun e : Fin (sides t) =>
    Complex.equivRealProd (vertex a c t e)

theorem tileVertexSet_octagon (a c : ℝ) :
    tileVertexSet a c 0 = Set.range fun e : Fin 8 => octagon a c e.val := by
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨⟨e.val, e.isLt⟩, ?_⟩
    exact octagon_vertex_eq a c e
  · rintro ⟨e, rfl⟩
    refine ⟨⟨e.val, by simp [sides]⟩, ?_⟩
    exact (octagon_vertex_eq a c e).symm

theorem tileVertexSet_diamond (a c : ℝ) :
    tileVertexSet a c 1 = Set.range fun e : Fin 4 => diamond c e.val := by
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨⟨e.val, e.isLt⟩, ?_⟩
    exact diamond_vertex_eq a c e
  · rintro ⟨e, rfl⟩
    refine ⟨⟨e.val, by simp [sides]⟩, ?_⟩
    exact (diamond_vertex_eq a c e).symm

/-- For every proper cut, the half-plane region is exactly the convex hull of
the renderer's vertex list. -/
theorem tileRegion_eq_convexHull (a c : ℝ) (hc : 0 < c)
    (hcut : 2 * c < a) (t : Fin 2) :
    tileRegion a c t = convexHull ℝ (tileVertexSet a c t) := by
  fin_cases t
  · exact (octagonRegion_eq_convexHull a c hc hcut).trans
      (congrArg (convexHull ℝ) (tileVertexSet_octagon a c).symm)
  · exact (diamondRegion_eq_convexHull c hc).trans
      (congrArg (convexHull ℝ) (tileVertexSet_diamond a c).symm)

/-- The vertex polygons, not just their auxiliary half-plane regions, tile
the plane for every proper cut. -/
theorem polygons_tile_plane (a c : ℝ) (hc : 0 < c)
    (hcut : 2 * c < a) :
    CoversSpace
        (fundamentalCellCopies (latticeU a) (latticeV a)
          (fun t : Fin 2 => convexHull ℝ (tileVertexSet a c t))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies (latticeU a) (latticeV a)
          (fun t : Fin 2 => convexHull ℝ (tileVertexSet a c t))) := by
  have hregions : tileRegion a c =
      fun t : Fin 2 => convexHull ℝ (tileVertexSet a c t) := by
    funext t
    exact tileRegion_eq_convexHull a c hc hcut t
  simpa only [hregions] using tiles_plane a c hc hcut

/-- Convex hull of the exact renderer vertices of the tile at {lean}`(i, j, t)`. -/
@[expose] noncomputable def tilePolygon (a c : ℝ) (i j : ℤ) (t : Fin 2) :
    Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range fun e : Fin (sides t) =>
    Complex.equivRealProd (tileVertex a c i j t e))

theorem cellCopy_eq_tilePolygon (a c : ℝ) (i j : ℤ) (t : Fin 2) :
    fundamentalCellCopies (latticeU a) (latticeV a)
        (fun t : Fin 2 => convexHull ℝ (tileVertexSet a c t)) ((i, j), t) =
      tilePolygon a c i j t := by
  change translateRegion (latticeShift (latticeU a) (latticeV a) (i, j))
    (convexHull ℝ (tileVertexSet a c t)) = _
  rw [translateRegion_convexHull, latticeShift_square, tilePolygon,
    tileVertexSet, ← Set.range_comp]
  congr 2
  funext e
  apply Prod.ext <;> simp [Complex.equivRealProd, tileVertex, add_comm]

/-- Every point is in some indexed vertex polygon, and distinct polygons
have disjoint interiors. -/
theorem tilePolygons_tile_plane (a c : ℝ) (hc : 0 < c)
    (hcut : 2 * c < a) :
    (∀ p : ℝ × ℝ, ∃ (i j : ℤ) (t : Fin 2), p ∈ tilePolygon a c i j t) ∧
      ∀ (i j : ℤ) (t : Fin 2) (i' j' : ℤ) (t' : Fin 2),
        (i ≠ i' ∨ j ≠ j' ∨ t ≠ t') →
        Disjoint (interior (tilePolygon a c i j t))
          (interior (tilePolygon a c i' j' t')) := by
  obtain ⟨hcover, hdisjoint⟩ := polygons_tile_plane a c hc hcut
  constructor
  · intro p
    obtain ⟨⟨⟨i, j⟩, t⟩, hp⟩ := hcover p
    exact ⟨i, j, t, by rwa [← cellCopy_eq_tilePolygon]⟩
  · intro i j t i' j' t' hne
    have hindex : (((i, j), t) : (ℤ × ℤ) × Fin 2) ≠ ((i', j'), t') := by
      intro h
      simp only [Prod.mk.injEq] at h
      rcases hne with h' | h' | h'
      · exact h' h.1.1
      · exact h' h.1.2
      · exact h' h.2
    have h := hdisjoint _ _ hindex
    rwa [cellCopy_eq_tilePolygon, cellCopy_eq_tilePolygon] at h

/-- The exact renderer cut is covered for the full nonzero slider range. -/
theorem slider_tilePolygons_tile_plane
    (size level : ℝ) (hsize : 0 < size)
    (hlevel : 0 < level) (hlevel1 : level ≤ 1) :
    (∀ p : ℝ × ℝ, ∃ (i j : ℤ) (t : Fin 2),
      p ∈ tilePolygon (rendererCell size level).1
        (rendererCell size level).2.1 i j t) ∧
      ∀ (i j : ℤ) (t : Fin 2) (i' j' : ℤ) (t' : Fin 2),
        (i ≠ i' ∨ j ≠ j' ∨ t ≠ t') →
        Disjoint
          (interior (tilePolygon (rendererCell size level).1
            (rendererCell size level).2.1 i j t))
          (interior (tilePolygon (rendererCell size level).1
            (rendererCell size level).2.1 i' j' t')) := by
  have hcut := rendererCell_proper_cut size level hsize hlevel hlevel1
  exact tilePolygons_tile_plane (rendererCell size level).1
    (rendererCell size level).2.1 hcut.1 hcut.2

/-- Square vertices in the real plane, indexed cyclically. -/
@[expose] def squareCorner (a : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (a, 0)
  | 2 => (a, a)
  | _ => (0, a)

theorem mem_squareRegion_iff (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    p ∈ polygonRegion (squareCorner a) 4 ↔
      0 ≤ p.1 ∧ p.1 ≤ a ∧ 0 ≤ p.2 ∧ p.2 ≤ a := by
  simp only [polygonRegion, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    simp only [squareCorner, parallelogramDet, Prod.fst_sub, Prod.snd_sub,
      Nat.reduceAdd, Nat.reduceMod] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h0, h1, h2, h3⟩ i hi
    interval_cases i <;>
      simp only [squareCorner, parallelogramDet, Prod.fst_sub, Prod.snd_sub,
        Nat.reduceAdd, Nat.reduceMod] <;>
      nlinarith

@[expose] noncomputable def squarePolygon (a : ℝ) (i j : ℤ) :
    Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range fun e : Fin 4 =>
    Complex.equivRealProd
      (squareVertex a e + ⟨(i : ℝ) * a, (j : ℝ) * a⟩))

theorem squareHull_eq_cell (a : ℝ) (ha : 0 < a)
    (hdet : parallelogramDet (latticeU a) (latticeV a) ≠ 0) :
    convexHull ℝ (Set.range fun e : Fin 4 =>
      Complex.equivRealProd (squareVertex a e)) =
      latticeParallelogram (latticeU a) (latticeV a) hdet := by
  have hset :
      (Set.range fun e : Fin 4 =>
        Complex.equivRealProd (squareVertex a e)) =
        squareCorner a '' Set.Iio 4 := by
    ext p
    constructor
    · rintro ⟨e, rfl⟩
      refine ⟨e.val, Set.mem_Iio.mpr e.isLt, ?_⟩
      fin_cases e <;> simp [squareCorner, squareVertex]
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < 4 := Set.mem_Iio.mp hk
      refine ⟨⟨k, hk'⟩, ?_⟩
      interval_cases k <;> simp [squareCorner, squareVertex]
  have hcorner :
      squareCorner a '' Set.Iio 4 =
        Set.range fun e : Fin 4 => squareCorner a e.val := by
    ext p
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, Set.mem_Iio.mp hk⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩
      exact ⟨k, Set.mem_Iio.mpr hk, rfl⟩
  have hregion : polygonRegion (squareCorner a) 4 =
      convexHull ℝ (Set.range fun e : Fin 4 => squareCorner a e.val) := by
    apply polygonRegion_eq_convexHull _ _ (by norm_num)
    · intro j hj
      rw [mem_squareRegion_iff a ha]
      interval_cases j <;> simp only [squareCorner] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
    · intro k hk1 hk2
      have hk : k < 3 := by omega
      interval_cases k <;>
        simp only [squareCorner, parallelogramDet, Prod.fst_sub,
          Prod.snd_sub, Nat.reduceAdd] <;>
        nlinarith [mul_pos ha ha]
  have hvertices :
      Set.range (fun e : Fin 4 =>
        Complex.equivRealProd (squareVertex a e)) =
        Set.range fun e : Fin 4 => squareCorner a e.val :=
    hset.trans hcorner
  rw [hvertices, ← hregion]
  ext p
  rw [mem_squareRegion_iff a ha, mem_squareCell_iff a ha hdet]

/-- The zero-cut squares of any positive size cover the plane, with
pairwise-disjoint interiors. -/
theorem squarePolygons_tile_plane (a : ℝ) (ha : 0 < a) :
    (∀ p : ℝ × ℝ, ∃ i j : ℤ, p ∈ squarePolygon a i j) ∧
      ∀ i j i' j' : ℤ, (i ≠ i' ∨ j ≠ j') →
        Disjoint (interior (squarePolygon a i j))
          (interior (squarePolygon a i' j')) := by
  have hdet := squareBasis_det_ne a ha
  obtain ⟨hcover, hdisjoint⟩ :=
    latticeParallelogram_translates_tile_plane
      (latticeU a) (latticeV a) hdet
  have hcopy (i j : ℤ) :
      translateRegion (latticeShift (latticeU a) (latticeV a) (i, j))
          (latticeParallelogram (latticeU a) (latticeV a) hdet) =
        squarePolygon a i j := by
    rw [← squareHull_eq_cell a ha hdet, translateRegion_convexHull,
      latticeShift_square, squarePolygon, ← Set.range_comp]
    congr 2
    funext e
    apply Prod.ext <;> simp [add_comm]
  constructor
  · intro p
    obtain ⟨⟨i, j⟩, hp⟩ := hcover p
    exact ⟨i, j, by rwa [← hcopy]⟩
  · intro i j i' j' hne
    have hindex : ((i, j) : ℤ × ℤ) ≠ (i', j') := by
      intro h
      simp only [Prod.mk.injEq] at h
      rcases hne with h' | h'
      · exact h' h.1
      · exact h' h.2
    have h := hdisjoint _ _ hindex
    rwa [hcopy, hcopy] at h

theorem tilePolygon_zero_cut (a : ℝ) (i j : ℤ) :
    tilePolygon a 0 i j 0 = squarePolygon a i j := by
  apply congrArg (convexHull ℝ)
  have hvertices :
      Set.range (fun e : Fin (sides (0 : Fin 2)) =>
        Complex.equivRealProd (tileVertex a 0 i j 0 e)) =
      Set.range (fun e : Fin 4 =>
        Complex.equivRealProd
          (squareVertex a e + ⟨(i : ℝ) * a, (j : ℝ) * a⟩)) := by
    ext p
    constructor
    · rintro ⟨e, rfl⟩
      let k : Fin 4 := ⟨(e.val + 1) / 2 % 4,
        Nat.mod_lt _ (by decide)⟩
      refine ⟨k, ?_⟩
      change Complex.equivRealProd
        (squareVertex a k + ⟨(i : ℝ) * a, (j : ℝ) * a⟩) =
        Complex.equivRealProd (tileVertex a 0 i j 0 e)
      exact congrArg
        (fun z : ℂ => Complex.equivRealProd
          (z + ⟨(i : ℝ) * a, (j : ℝ) * a⟩))
        (zero_cut_octagon a e).symm
    · rintro ⟨e, rfl⟩
      let k : Fin 8 := ⟨2 * e.val, by omega⟩
      refine ⟨k, ?_⟩
      change Complex.equivRealProd (tileVertex a 0 i j 0 k) =
        Complex.equivRealProd
          (squareVertex a e + ⟨(i : ℝ) * a, (j : ℝ) * a⟩)
      rw [tileVertex, zero_cut_octagon]
      have hk : (k.val + 1) / 2 % 4 = e.val := by
        dsimp [k]
        omega
      have hfin : (⟨(k.val + 1) / 2 % 4, by
          simpa [sides] using (show (k.val + 1) / 2 % 4 < 4 by omega)⟩ : Fin 4) = e := by
        exact Fin.ext hk
      rw [hfin]
  simpa only [tilePolygon, squarePolygon] using hvertices

private theorem diamondTile_zero_singleton (a : ℝ) (i j : ℤ) :
    tilePolygon a 0 i j 1 =
      {((i : ℝ) * a, (j : ℝ) * a)} := by
  have hvertices :
      Set.range (fun e : Fin (sides (1 : Fin 2)) =>
        Complex.equivRealProd (tileVertex a 0 i j 1 e)) =
      {((i : ℝ) * a, (j : ℝ) * a)} := by
    ext p
    constructor
    · rintro ⟨e, he⟩
      have he0 :
          Complex.equivRealProd
              (vertex a 0 1 e + ⟨(i : ℝ) * a, (j : ℝ) * a⟩) = p := by
        simpa only [tileVertex] using he
      rw [zero_cut_diamond] at he0
      have he' : ((i : ℝ) * a, (j : ℝ) * a) = p := by
        simpa [Complex.equivRealProd] using he0
      exact he'.symm
    · intro hp
      subst p
      refine ⟨⟨0, by simp [sides]⟩, ?_⟩
      change Complex.equivRealProd
        (vertex a 0 1 ⟨0, by simp [sides]⟩ +
          ⟨(i : ℝ) * a, (j : ℝ) * a⟩) = _
      rw [zero_cut_diamond]
      simp [Complex.equivRealProd]
  rw [tilePolygon, hvertices]
  simp

/-- The degenerate two-tile model at zero cut still tiles the plane in the
coverage and interior-disjointness sense: its diamond has empty interior. -/
theorem zero_cut_tilePolygons_tile_plane (a : ℝ) (ha : 0 < a) :
    (∀ p : ℝ × ℝ, ∃ (i j : ℤ) (t : Fin 2),
      p ∈ tilePolygon a 0 i j t) ∧
      ∀ (i j : ℤ) (t : Fin 2) (i' j' : ℤ) (t' : Fin 2),
        (i ≠ i' ∨ j ≠ j' ∨ t ≠ t') →
        Disjoint (interior (tilePolygon a 0 i j t))
          (interior (tilePolygon a 0 i' j' t')) := by
  obtain ⟨hsquareCover, hsquareDisjoint⟩ := squarePolygons_tile_plane a ha
  constructor
  · intro p
    obtain ⟨i, j, hp⟩ := hsquareCover p
    exact ⟨i, j, 0, by simpa [tilePolygon_zero_cut] using hp⟩
  · intro i j t i' j' t' hne
    fin_cases t <;> fin_cases t'
    · have hne' : i ≠ i' ∨ j ≠ j' := by
        rcases hne with hi | hj | ht
        · exact Or.inl hi
        · exact Or.inr hj
        · exact False.elim (ht rfl)
      change Disjoint
        (interior (tilePolygon a 0 i j (0 : Fin 2)))
        (interior (tilePolygon a 0 i' j' (0 : Fin 2)))
      rw [tilePolygon_zero_cut, tilePolygon_zero_cut]
      exact hsquareDisjoint i j i' j' hne'
    · change Disjoint
        (interior (tilePolygon a 0 i j (0 : Fin 2)))
        (interior (tilePolygon a 0 i' j' (1 : Fin 2)))
      rw [diamondTile_zero_singleton, interior_singleton]
      exact Set.disjoint_empty _
    · change Disjoint
        (interior (tilePolygon a 0 i j (1 : Fin 2)))
        (interior (tilePolygon a 0 i' j' (0 : Fin 2)))
      rw [diamondTile_zero_singleton, interior_singleton]
      exact (Set.disjoint_empty _).symm
    · change Disjoint
        (interior (tilePolygon a 0 i j (1 : Fin 2)))
        (interior (tilePolygon a 0 i' j' (1 : Fin 2)))
      rw [diamondTile_zero_singleton, interior_singleton]
      exact (Set.disjoint_empty _).symm

/-- Evaluating the cut-cell constructor at slider zero gives the degenerate
two-tile model, not the renderer's square-only branch. -/
theorem slider_zero_tilePolygons_tile_plane
    (size : ℝ) (hsize : 0 < size) :
    (∀ p : ℝ × ℝ, ∃ (i j : ℤ) (t : Fin 2),
      p ∈ tilePolygon (rendererCell size 0).1
        (rendererCell size 0).2.1 i j t) ∧
      ∀ (i j : ℤ) (t : Fin 2) (i' j' : ℤ) (t' : Fin 2),
        (i ≠ i' ∨ j ≠ j' ∨ t ≠ t') →
        Disjoint
          (interior (tilePolygon (rendererCell size 0).1
            (rendererCell size 0).2.1 i j t))
          (interior (tilePolygon (rendererCell size 0).1
            (rendererCell size 0).2.1 i' j' t')) := by
  rw [rendererCell_eq]
  simpa using zero_cut_tilePolygons_tile_plane (size * 2) (by positivity)

/-- The exact zero-slider square cell itself, at the renderer's cell size,
covers the plane with pairwise-disjoint interiors. -/
theorem slider_zero_squarePolygons_tile_plane
    (size : ℝ) (hsize : 0 < size) :
    (∀ p : ℝ × ℝ, ∃ i j : ℤ,
      p ∈ squarePolygon (rendererCell size 0).1 i j) ∧
      ∀ i j i' j' : ℤ, (i ≠ i' ∨ j ≠ j') →
        Disjoint
          (interior (squarePolygon (rendererCell size 0).1 i j))
          (interior (squarePolygon (rendererCell size 0).1 i' j')) := by
  rw [rendererCell_eq]
  simpa using squarePolygons_tile_plane (size * 2) (by positivity)

/-- The exact slider model covers the plane with pairwise-disjoint interiors:
one square per cell at zero, and an octagon and a diamond per cell otherwise. -/
theorem closed_slider_tilePolygons_tile_plane
    (size level : ℝ) (hsize : 0 < size)
    (hlevel0 : 0 ≤ level) (hlevel1 : level ≤ 1) :
    if level = 0 then
      (∀ p : ℝ × ℝ, ∃ i j : ℤ,
        p ∈ squarePolygon (rendererCell size level).1 i j) ∧
        ∀ i j i' j' : ℤ, (i ≠ i' ∨ j ≠ j') →
          Disjoint
            (interior (squarePolygon (rendererCell size level).1 i j))
            (interior (squarePolygon (rendererCell size level).1 i' j'))
    else
      (∀ p : ℝ × ℝ, ∃ (i j : ℤ) (t : Fin 2),
        p ∈ tilePolygon (rendererCell size level).1
          (rendererCell size level).2.1 i j t) ∧
        ∀ (i j : ℤ) (t : Fin 2) (i' j' : ℤ) (t' : Fin 2),
          (i ≠ i' ∨ j ≠ j' ∨ t ≠ t') →
          Disjoint
            (interior (tilePolygon (rendererCell size level).1
              (rendererCell size level).2.1 i j t))
            (interior (tilePolygon (rendererCell size level).1
              (rendererCell size level).2.1 i' j' t')) := by
  by_cases hzero : level = 0
  · subst level
    rw [ite_eq_left rfl]
    exact slider_zero_squarePolygons_tile_plane size hsize
  · rw [ite_eq_right hzero]
    exact slider_tilePolygons_tile_plane size level hsize
      (lt_of_le_of_ne hlevel0 (Ne.symm hzero)) hlevel1

end Tessella.Proofs.TruncatedSquare
