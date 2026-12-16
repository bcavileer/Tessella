module

public import Tessella.Proofs.Core.Geometry.Transformations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic


/-!
# Tessella.Proofs.Core.Geometry.Polygon

* **Assurance tier:** Exact model (Mathlib proof).
* **Proof boundary:** Proves properties of the exact mathematical model under standard axioms; does not verify host {name}`Float` pruning or rendering.
-/

public section

namespace Tessella.Exact

open PeriodicSpec

/-- A point satisfying the three oriented edge inequalities of a positively
oriented triangle belongs to its convex hull. -/
theorem triangleHalfPlane_mem_convexHull
    (a b c point : ℝ × ℝ)
    (horient : 0 < parallelogramDet (b - a) (c - a))
    (hab : 0 ≤ parallelogramDet (b - a) (point - a))
    (hbc : 0 ≤ parallelogramDet (c - b) (point - b))
    (hca : 0 ≤ parallelogramDet (a - c) (point - c)) :
    point ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  let wa := parallelogramDet (c - b) (point - b) /
    parallelogramDet (b - a) (c - a)
  let wb := parallelogramDet (a - c) (point - c) /
    parallelogramDet (b - a) (c - a)
  let wc := parallelogramDet (b - a) (point - a) /
    parallelogramDet (b - a) (c - a)
  have hwa : 0 ≤ wa := div_nonneg hbc horient.le
  have hwb : 0 ≤ wb := div_nonneg hca horient.le
  have hwc : 0 ≤ wc := div_nonneg hab horient.le
  have hsum : wa + wb + wc = 1 := by
    rw [show wa + wb + wc =
        (parallelogramDet (c - b) (point - b) +
          parallelogramDet (a - c) (point - c) +
          parallelogramDet (b - a) (point - a)) /
          parallelogramDet (b - a) (c - a) by
          dsimp [wa, wb, wc]
          ring]
    rw [div_eq_iff (ne_of_gt horient)]
    simp [parallelogramDet]
    ring
  have hrepr : wa • a + wb • b + wc • c = point := by
    apply Prod.ext
    · change
        (parallelogramDet (c - b) (point - b) /
            parallelogramDet (b - a) (c - a)) * a.1 +
          (parallelogramDet (a - c) (point - c) /
            parallelogramDet (b - a) (c - a)) * b.1 +
          (parallelogramDet (b - a) (point - a) /
            parallelogramDet (b - a) (c - a)) * c.1 = point.1
      field_simp [ne_of_gt horient]
      simp [parallelogramDet]
      ring
    · change
        (parallelogramDet (c - b) (point - b) /
            parallelogramDet (b - a) (c - a)) * a.2 +
          (parallelogramDet (a - c) (point - c) /
            parallelogramDet (b - a) (c - a)) * b.2 +
          (parallelogramDet (b - a) (point - a) /
            parallelogramDet (b - a) (c - a)) * c.2 = point.2
      field_simp [ne_of_gt horient]
      simp [parallelogramDet]
      ring
  let weights : Fin 3 → ℝ := ![wa, wb, wc]
  let vertices : Fin 3 → ℝ × ℝ := ![a, b, c]
  have hweights : ∀ i, 0 ≤ weights i := by
    intro i
    fin_cases i <;> simp [weights] <;> assumption
  have hweights_sum : ∑ i, weights i = 1 := by
    simpa [weights, Fin.sum_univ_succ, add_assoc] using hsum
  have hvertices : ∀ i, vertices i ∈ ({a, b, c} : Set (ℝ × ℝ)) := by
    intro i
    fin_cases i <;> simp [vertices]
  have hpoint : ∑ i, weights i • vertices i = point := by
    simpa [weights, vertices, Fin.sum_univ_succ, add_assoc] using hrepr
  exact mem_convexHull_of_exists_fintype weights vertices
    hweights hweights_sum hvertices hpoint

/-- A set contained in a closed half-plane has its interior strictly on the
open side, provided the boundary line is non-degenerate. -/
theorem interior_subset_strict_halfPlane (normal anchor : ℝ × ℝ)
    (hnormal : normal ≠ 0) (region : Set (ℝ × ℝ))
    (hregion : ∀ q ∈ region,
      0 ≤ parallelogramDet normal (q - anchor))
    {point : ℝ × ℝ} (hpoint : point ∈ interior region) :
    0 < parallelogramDet normal (point - anchor) := by
  let perpendicular : ℝ × ℝ := (-normal.2, normal.1)
  have hcontinuous : Continuous fun t : ℝ => point - t • perpendicular := by
    fun_prop
  have heventually :
      ∀ᶠ t in nhds (0 : ℝ), point - t • perpendicular ∈ interior region := by
    apply hcontinuous.continuousAt.eventually
    simpa using isOpen_interior.mem_nhds hpoint
  obtain ⟨t, ht, hnear⟩ := heventually.exists_gt
  have hside := hregion _ (interior_subset hnear)
  have hnorm : 0 < normal.1 * normal.1 + normal.2 * normal.2 := by
    rcases normal with ⟨nx, ny⟩
    have hne : nx ≠ 0 ∨ ny ≠ 0 := by
      by_contra h
      push Not at h
      exact hnormal (by simp [h.1, h.2])
    rcases hne with hx | hy
    · nlinarith [mul_self_pos.2 hx, mul_self_nonneg ny]
    · nlinarith [mul_self_pos.2 hy, mul_self_nonneg nx]
  simp only [perpendicular, parallelogramDet, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hside ⊢
  nlinarith [mul_pos ht hnorm]

namespace PeriodicSpec

/-- A sign sequence that starts nonnegative and ends nonpositive has an
adjacent pair with those respective signs. -/
theorem exists_sign_change (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (h0 : 0 ≤ f 0) (hend : f m ≤ 0) :
    ∃ k, k < m ∧ 0 ≤ f k ∧ f (k + 1) ≤ 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hmid : f m ≤ 0
      · rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exact ⟨0, by omega, h0, hend⟩
        · obtain ⟨k, hk, hleft, hright⟩ := ih hpos hmid
          exact ⟨k, by omega, hleft, hright⟩
      · exact ⟨m, by omega, le_of_lt (lt_of_not_ge hmid), hend⟩

private theorem det_flip (a w p : ℝ × ℝ) :
    parallelogramDet (a - w) (p - w) =
      -parallelogramDet (w - a) (p - a) := by
  simp only [parallelogramDet, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Every point in all closed edge half-planes of a cyclic polygon lies in a
fan triangle rooted at its first vertex. -/
theorem fan_triangle_of_edges (v : ℕ → ℝ × ℝ) (n : ℕ) (hn : 3 ≤ n)
    (point : ℝ × ℝ)
    (hedge : ∀ i, i < n →
      0 ≤ parallelogramDet (v ((i + 1) % n) - v i) (point - v i)) :
    ∃ k, 1 ≤ k ∧ k + 1 < n ∧
      0 ≤ parallelogramDet (v k - v 0) (point - v 0) ∧
      0 ≤ parallelogramDet (v (k + 1) - v k) (point - v k) ∧
      0 ≤ parallelogramDet (v 0 - v (k + 1)) (point - v (k + 1)) := by
  let f : ℕ → ℝ := fun k =>
    parallelogramDet (v (k + 1) - v 0) (point - v 0)
  have h0 : 0 ≤ f 0 := by
    have h := hedge 0 (by omega)
    rwa [show (0 + 1) % n = 1 from Nat.mod_eq_of_lt (by omega)] at h
  have hend : f (n - 2) ≤ 0 := by
    have h := hedge (n - 1) (by omega)
    rw [show (n - 1 + 1) % n = 0 by
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.mod_self n,
      det_flip] at h
    change parallelogramDet (v (n - 2 + 1) - v 0) (point - v 0) ≤ 0
    rw [show n - 2 + 1 = n - 1 by omega]
    linarith
  obtain ⟨k, hk, hk1, hk2⟩ :=
    exists_sign_change f (n - 2) (by omega) h0 hend
  refine ⟨k + 1, by omega, by omega, hk1, ?_, ?_⟩
  · have h := hedge (k + 1) (by omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at h
  · rw [det_flip]
    change f (k + 1) ≤ 0 at hk2
    change 0 ≤ -f (k + 1)
    linarith

end PeriodicSpec

/-- Opposite sides of any non-degenerate line have disjoint interiors. -/
theorem disjoint_interior_of_linear_separation (α β k : ℝ)
    (hne : α ≠ 0 ∨ β ≠ 0) (first second : Set (ℝ × ℝ))
    (hfirst : ∀ q ∈ first, k ≤ α * q.1 + β * q.2)
    (hsecond : ∀ q ∈ second, α * q.1 + β * q.2 ≤ k) :
    Disjoint (interior first) (interior second) := by
  have hnorm : 0 < α * α + β * β := by
    rcases hne with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg β]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg α]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (α * α + β * β) = k :=
    ⟨k / (α * α + β * β), div_mul_cancel₀ k (ne_of_gt hnorm)⟩
  let anchor : ℝ × ℝ := (s * α, s * β)
  have hside (q : ℝ × ℝ) :
      parallelogramDet (β, -α) (q - anchor) = α * q.1 + β * q.2 - k := by
    simp only [parallelogramDet, anchor, Prod.fst_sub, Prod.snd_sub]
    linear_combination (-1 : ℝ) * hs
  have hsideNeg (q : ℝ × ℝ) :
      parallelogramDet (-β, α) (q - anchor) = -(α * q.1 + β * q.2 - k) := by
    rw [← hside]
    simp only [parallelogramDet]
    ring
  have hnormal : ((β, -α) : ℝ × ℝ) ≠ 0 := by
    intro h
    have h1 : β = 0 := congrArg Prod.fst h
    have h2 : -α = 0 := congrArg Prod.snd h
    rcases hne with h | h
    · exact h (by linarith)
    · exact h h1
  have hnormalNeg : ((-β, α) : ℝ × ℝ) ≠ 0 := by
    intro h
    have h1 : -β = 0 := congrArg Prod.fst h
    have h2 : α = 0 := congrArg Prod.snd h
    rcases hne with h | h
    · exact h h2
    · exact h (by linarith)
  apply Set.disjoint_left.mpr
  intro point h1 h2
  have hpos := interior_subset_strict_halfPlane (β, -α) anchor hnormal first
    (fun q hq => by rw [hside]; linarith [hfirst q hq]) h1
  have hneg := interior_subset_strict_halfPlane (-β, α) anchor hnormalNeg second
    (fun q hq => by rw [hsideNeg]; linarith [hsecond q hq]) h2
  rw [hside] at hpos
  rw [hsideNeg] at hneg
  linarith

/-- Closed region to the left of every directed edge of a cyclic real vertex
list. -/
@[expose] def polygonRegion (v : ℕ → ℝ × ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∀ i, i < n →
    0 ≤ parallelogramDet (v ((i + 1) % n) - v i) (p - v i)}

theorem polygonRegion_congr (v w : ℕ → ℝ × ℝ) (n : ℕ)
    (h : ∀ i, i < n → v i = w i) :
    polygonRegion v n = polygonRegion w n := by
  ext point
  constructor <;> intro hp i hi
  · simpa only [h ((i + 1) % n) (Nat.mod_lt _ (by omega)), h i hi] using hp i hi
  · simpa only [h ((i + 1) % n) (Nat.mod_lt _ (by omega)), h i hi] using hp i hi

theorem polygonRegion_convex (v : ℕ → ℝ × ℝ) (n : ℕ) :
    Convex ℝ (polygonRegion v n) := by
  intro p hp q hq s t hs ht hst i hi
  have hpEdge := hp i hi
  have hqEdge := hq i hi
  have htranslate :
      s • p + t • q - v i = s • (p - v i) + t • (q - v i) := by
    apply Prod.ext
    · simp
      linear_combination hst * (v i).1
    · simp
      linear_combination hst * (v i).2
  have hlinear :
      parallelogramDet (v ((i + 1) % n) - v i) (s • p + t • q - v i) =
        s * parallelogramDet (v ((i + 1) % n) - v i) (p - v i) +
        t * parallelogramDet (v ((i + 1) % n) - v i) (q - v i) := by
    rw [htranslate]
    simp [parallelogramDet]
    ring
  change 0 ≤ parallelogramDet (v ((i + 1) % n) - v i) (s • p + t • q - v i)
  rw [hlinear]
  exact add_nonneg (mul_nonneg hs hpEdge) (mul_nonneg ht hqEdge)

/-- The half-plane intersection equals the convex hull of a cyclic polygon's
vertices when all vertices lie in the region and its fan triangles are
positively oriented. -/
theorem polygonRegion_eq_convexHull (v : ℕ → ℝ × ℝ) (n : ℕ) (hn : 3 ≤ n)
    (hinside : ∀ j, j < n → v j ∈ polygonRegion v n)
    (hfan : ∀ k, 1 ≤ k → k + 1 < n →
      0 < parallelogramDet (v k - v 0) (v (k + 1) - v 0)) :
    polygonRegion v n =
      convexHull ℝ (Set.range fun i : Fin n => v i.val) := by
  have hrange : v '' Set.Iio n =
      Set.range fun i : Fin n => v i.val := by
    ext point
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Set.mem_Iio.mp hi⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, Set.mem_Iio.mpr hi, rfl⟩
  rw [← hrange]
  apply Set.Subset.antisymm
  · intro point hpoint
    change ∀ i, i < n →
      0 ≤ parallelogramDet (v ((i + 1) % n) - v i) (point - v i) at hpoint
    obtain ⟨k, hk1, hk2, hab, hbc, hca⟩ :=
      PeriodicSpec.fan_triangle_of_edges v n hn point hpoint
    have hhull := triangleHalfPlane_mem_convexHull (v 0) (v k) (v (k + 1))
      point (hfan k hk1 hk2) hab hbc hca
    refine convexHull_mono ?_ hhull
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, Set.mem_Iio.mpr (by omega), rfl⟩
    · exact ⟨k, Set.mem_Iio.mpr (by omega), rfl⟩
    · exact ⟨k + 1, Set.mem_Iio.mpr hk2, rfl⟩
  · refine convexHull_min ?_ (polygonRegion_convex v n)
    rintro _ ⟨j, hj, rfl⟩
    exact hinside j (Set.mem_Iio.mp hj)

namespace PeriodicSpec

/-- Translating a convex hull translates its generating set. -/
theorem translateRegion_convexHull (v : ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    translateRegion v (convexHull ℝ s) =
      convexHull ℝ ((fun x => v + x) '' s) := by
  have h := (AffineEquiv.constVAdd ℝ (ℝ × ℝ) v).toAffineMap.image_convexHull s
  ext x
  rw [mem_translateRegion_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : v + y ∈ (AffineEquiv.constVAdd ℝ (ℝ × ℝ) v).toAffineMap ''
        convexHull ℝ s := ⟨y, hy, rfl⟩
    rw [h] at this
    exact this
  · intro hx
    have : x ∈ (AffineEquiv.constVAdd ℝ (ℝ × ℝ) v).toAffineMap ''
        convexHull ℝ s := by
      rw [h]
      exact hx
    obtain ⟨y, hy, rfl⟩ := this
    exact ⟨y, hy, rfl⟩

end PeriodicSpec

end Tessella.Exact
