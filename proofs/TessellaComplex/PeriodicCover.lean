module

public import TessellaComplex.Transformations
public import TessellaExact.PeriodicCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Geometric soundness of exact periodic-cover certificates

The checker lives in the Mathlib-free exact library. This module proves that
its algebraic certificates imply half-plane containment in the real plane.
-/

public section

namespace TessellaExact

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

/-- Real-plane image of an exact point. -/
@[expose] noncomputable def PointQ.toPlane {d : Int} (p : PointQ d) :
    ℝ × ℝ :=
  (p.x.toReal, p.y.toReal)

theorem PointQ.toPlane_add {d : Int} (p q : PointQ d) :
    (p + q).toPlane = p.toPlane + q.toPlane := by
  apply Prod.ext
  · exact QuadraticInt.toReal_add p.x q.x
  · exact QuadraticInt.toReal_add p.y q.y

theorem PointQ.toPlane_sub {d : Int} (p q : PointQ d) :
    (p - q).toPlane = p.toPlane - q.toPlane := by
  apply Prod.ext
  · exact QuadraticInt.toReal_sub p.x q.x
  · exact QuadraticInt.toReal_sub p.y q.y

theorem PointQ.toPlane_scale {d : Int} (p : PointQ d) (k : Int) :
    (p.scale k).toPlane = (k : ℝ) • p.toPlane := by
  apply Prod.ext <;>
    simp [PointQ.scale, QuadraticInt.scale, PointQ.toPlane,
      QuadraticInt.toReal, Int.cast_mul] <;> ring

theorem PointQ.squaredLength_toReal {d : Int} (hd : 0 ≤ d)
    (p : PointQ d) :
    p.squaredLength.toReal =
      p.toPlane.1 * p.toPlane.1 + p.toPlane.2 * p.toPlane.2 := by
  change QuadraticInt.toReal
      (QuadraticInt.add (QuadraticInt.mul p.x p.x)
        (QuadraticInt.mul p.y p.y)) = _
  rw [QuadraticInt.toReal_add, QuadraticInt.toReal_mul hd,
    QuadraticInt.toReal_mul hd]
  rfl

theorem PeriodicSpec.cellOffset_toPlane {d : Int}
    (spec : PeriodicSpec d) (i j : Int) :
    (spec.cellOffset i j).toPlane =
      latticeShift spec.latticeU.toPlane spec.latticeV.toPlane (i, j) := by
  apply Prod.ext <;>
    simp [PeriodicSpec.cellOffset, latticeShift, PointQ.toPlane_add,
      PointQ.toPlane_scale]

theorem PointQ.cross_toReal {d : Int} (hd : 0 ≤ d)
    (p q : PointQ d) :
    (p.cross q).toReal = parallelogramDet p.toPlane q.toPlane := by
  change (QuadraticInt.sub (QuadraticInt.mul p.x q.y)
    (QuadraticInt.mul p.y q.x)).toReal = _
  rw [QuadraticInt.toReal_sub, QuadraticInt.toReal_mul hd,
    QuadraticInt.toReal_mul hd]
  rfl

private theorem sqrt_spec {d : Int} (hd : 0 ≤ d) :
    ∃ s : ℝ, 0 ≤ s ∧ s * s = (d : ℝ) ∧ s = √(d : ℝ) :=
  ⟨√(d : ℝ), Real.sqrt_nonneg _,
    Real.mul_self_sqrt (by exact_mod_cast hd), rfl⟩

/-- Soundness of the exact quadratic-integer nonnegativity test. -/
theorem QuadraticInt.isNonneg_sound {d : Int} (hd : 0 ≤ d)
    (x : QuadraticInt d) (h : x.isNonneg = true) :
    0 ≤ x.toReal := by
  obtain ⟨s, hs0, hs, hsd⟩ := sqrt_spec hd
  simp only [QuadraticInt.isNonneg, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [QuadraticInt.toReal, ← hsd]
  have hbs : (x.b : ℝ) * s * ((x.b : ℝ) * s) =
      (d : ℝ) * x.b * x.b := by
    calc
      (x.b : ℝ) * s * ((x.b : ℝ) * s) =
          x.b * x.b * (s * s) := by ring
      _ = (d : ℝ) * x.b * x.b := by rw [hs]; ring
  rcases h with (⟨ha, hb⟩ | ⟨ha, hsq⟩) | ⟨hb, hsq⟩
  · have ha' : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ x.b := by exact_mod_cast hb
    positivity
  · have ha' : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
    have hsq' : (d : ℝ) * x.b * x.b ≤ (x.a : ℝ) * x.a := by
      exact_mod_cast hsq
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos (show (0 : ℝ) < -(x.b * s) - x.a by linarith)
      (show (0 : ℝ) < -(x.b * s) + x.a by linarith)]
  · have hb' : (0 : ℝ) ≤ x.b := by exact_mod_cast hb
    have hsq' : (x.a : ℝ) * x.a ≤ (d : ℝ) * x.b * x.b := by
      exact_mod_cast hsq
    have hbs0 : (0 : ℝ) ≤ x.b * s := mul_nonneg hb' hs0
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos (show (0 : ℝ) < -x.a - x.b * s by linarith)
      (show (0 : ℝ) < -x.a + x.b * s by linarith)]

/-- Soundness of the exact quadratic-integer strict positivity test. -/
theorem QuadraticInt.isPos_sound {d : Int} (hd : 0 < d)
    (x : QuadraticInt d) (h : x.isPos = true) :
    0 < x.toReal := by
  obtain ⟨s, hs0, hs, hsd⟩ := sqrt_spec hd.le
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hspos : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hs
      linarith
  simp only [QuadraticInt.isPos, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [QuadraticInt.toReal, ← hsd]
  have hbs : (x.b : ℝ) * s * ((x.b : ℝ) * s) =
      (d : ℝ) * x.b * x.b := by
    calc
      (x.b : ℝ) * s * ((x.b : ℝ) * s) =
          x.b * x.b * (s * s) := by ring
      _ = (d : ℝ) * x.b * x.b := by rw [hs]; ring
  rcases h with ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hsq⟩) | ⟨hb, hsq⟩
  · have ha' : (0 : ℝ) < x.a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ x.b := by exact_mod_cast hb
    positivity
  · have ha' : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < x.b := by exact_mod_cast hb
    positivity
  · have ha' : (0 : ℝ) < x.a := by exact_mod_cast ha
    have hsq' : (d : ℝ) * x.b * x.b < (x.a : ℝ) * x.a := by
      exact_mod_cast hsq
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ -(x.b * s) - x.a by linarith)
      (show (0 : ℝ) ≤ -(x.b * s) + x.a by linarith)]
  · have hb' : (0 : ℝ) < x.b := by exact_mod_cast hb
    have hsq' : (x.a : ℝ) * x.a < (d : ℝ) * x.b * x.b := by
      exact_mod_cast hsq
    have hbs0 : (0 : ℝ) < x.b * s := mul_pos hb' hspos
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ -x.a - x.b * s by linarith)
      (show (0 : ℝ) ≤ -x.a + x.b * s by linarith)]

/-- Real half-plane represented by an exact directed line. -/
@[expose] noncomputable def HalfPlane.Holds {d : Int}
    (line : HalfPlane d) (point : ℝ × ℝ) : Prop :=
  0 ≤ parallelogramDet
    (line.2.toPlane - line.1.toPlane) (point - line.1.toPlane)

theorem HalfPlane.side_toReal {d : Int} (hd : 0 ≤ d)
    (line : HalfPlane d) (point : PointQ d) :
    (line.side point).toReal =
      parallelogramDet (line.2.toPlane - line.1.toPlane)
        (point.toPlane - line.1.toPlane) := by
  rw [HalfPlane.side, PointQ.cross_toReal hd]
  simp only [PointQ.toPlane_sub]

private abbrev RealLine := (ℝ × ℝ) × (ℝ × ℝ)

private def realSide (line : RealLine) (point : ℝ × ℝ) : ℝ :=
  parallelogramDet (line.2 - line.1) (point - line.1)

private theorem real_farkas_identity (h1 h2 target : RealLine)
    (point : ℝ × ℝ) :
    parallelogramDet (h1.2 - h1.1) (h2.2 - h2.1) *
        realSide target point =
      parallelogramDet (target.2 - target.1) (h2.2 - h2.1) *
          realSide h1 point +
        parallelogramDet (h1.2 - h1.1) (target.2 - target.1) *
          realSide h2 point +
        (parallelogramDet (h1.2 - h1.1) (h2.2 - h2.1) *
            realSide target h1.1 -
          parallelogramDet (h1.2 - h1.1) (target.2 - target.1) *
            realSide h2 h1.1) := by
  simp [realSide, parallelogramDet]
  ring

theorem HalfPlane.Holds_translate {d : Int} (line : HalfPlane d)
    (offset : PointQ d) (point : ℝ × ℝ) :
    (line.translate offset).Holds point ↔
      line.Holds (point - offset.toPlane) := by
  simp only [HalfPlane.Holds, HalfPlane.translate, PointQ.toPlane_add]
  have hnormal :
      (line.2.toPlane + offset.toPlane) -
        (line.1.toPlane + offset.toPlane) =
          line.2.toPlane - line.1.toPlane := by
    abel
  have hpoint :
      point - (line.1.toPlane + offset.toPlane) =
        (point - offset.toPlane) - line.1.toPlane := by
    abel
  rw [hnormal, hpoint]

/-- If two context half-planes imply a directed target line according to the
exact Farkas checker, their real closed half-planes satisfy the same
implication. -/
theorem HalfPlane.implied_sound {d : Int} (hd : 0 < d)
    (context : List (HalfPlane d)) (target : HalfPlane d)
    (hcheck : HalfPlane.implied context target = true)
    (point : ℝ × ℝ) (hcontext : ∀ line ∈ context, line.Holds point) :
    target.Holds point := by
  simp only [HalfPlane.implied, List.any_eq_true, Bool.and_eq_true] at hcheck
  obtain ⟨h1, hm1, h2, hm2, ⟨⟨hμ0, hμ1⟩, hμ2⟩, hC⟩ := hcheck
  have H1 := hcontext h1 hm1
  have H2 := hcontext h2 hm2
  let mu0 := ((h1.2 - h1.1).cross (h2.2 - h2.1)).toReal
  let mu1 := ((target.2 - target.1).cross (h2.2 - h2.1)).toReal
  let mu2 := ((h1.2 - h1.1).cross (target.2 - target.1)).toReal
  let real1 : RealLine := (h1.1.toPlane, h1.2.toPlane)
  let real2 : RealLine := (h2.1.toPlane, h2.2.toPlane)
  let realTarget : RealLine := (target.1.toPlane, target.2.toPlane)
  let targetSide := realSide realTarget
  let firstSide := realSide real1
  let secondSide := realSide real2
  have hmu0 : 0 < mu0 := by
    exact QuadraticInt.isPos_sound hd _ hμ0
  have hmu1 : 0 ≤ mu1 := by
    exact QuadraticInt.isNonneg_sound hd.le _ hμ1
  have hmu2 : 0 ≤ mu2 := by
    exact QuadraticInt.isNonneg_sound hd.le _ hμ2
  have hmu0Eq :
      mu0 = parallelogramDet
        (h1.2.toPlane - h1.1.toPlane)
        (h2.2.toPlane - h2.1.toPlane) := by
    dsimp [mu0]
    rw [PointQ.cross_toReal hd.le]
    simp only [PointQ.toPlane_sub]
  have hmu1Eq :
      mu1 = parallelogramDet
        (target.2.toPlane - target.1.toPlane)
        (h2.2.toPlane - h2.1.toPlane) := by
    dsimp [mu1]
    rw [PointQ.cross_toReal hd.le]
    simp only [PointQ.toPlane_sub]
  have hmu2Eq :
      mu2 = parallelogramDet
        (h1.2.toPlane - h1.1.toPlane)
        (target.2.toPlane - target.1.toPlane) := by
    dsimp [mu2]
    rw [PointQ.cross_toReal hd.le]
    simp only [PointQ.toPlane_sub]
  have hC' :
      0 ≤ mu0 * targetSide h1.1.toPlane -
        mu2 * secondSide h1.1.toPlane := by
    have hC := QuadraticInt.isNonneg_sound hd.le _ hC
    change 0 ≤ (QuadraticInt.sub (QuadraticInt.mul _ _)
      (QuadraticInt.mul _ _)).toReal at hC
    rw [QuadraticInt.toReal_sub, QuadraticInt.toReal_mul hd.le,
      QuadraticInt.toReal_mul hd.le] at hC
    simpa [mu0, mu2, targetSide, secondSide, realSide, real1,
      real2, realTarget, HalfPlane.side_toReal hd.le] using hC
  have hCeq :
      (mu0 * targetSide h1.1.toPlane -
        mu2 * secondSide h1.1.toPlane) =
        mu0 * targetSide point -
          mu1 * firstSide point - mu2 * secondSide point := by
    have hidentity :=
      real_farkas_identity real1 real2 realTarget point
    rw [← hmu0Eq, ← hmu1Eq, ← hmu2Eq] at hidentity
    linarith
  have hfirst : 0 ≤ firstSide point := by
    simpa [HalfPlane.Holds, firstSide, realSide, real1] using H1
  have hsecond : 0 ≤ secondSide point := by
    simpa [HalfPlane.Holds, secondSide, realSide, real2] using H2
  have htarget : 0 ≤ targetSide point := by
    nlinarith [mul_nonneg hmu1 hfirst,
      mul_nonneg hmu2 hsecond, hC', hmu0, hCeq]
  exact htarget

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

variable {d : Int}

/-- The polygonal region represented by the closed supporting half-planes of
one exact tile's counterclockwise edges. -/
@[expose] noncomputable def tileRegion (spec : PeriodicSpec d)
    (tile : Nat) : Set (ℝ × ℝ) :=
  {p | ∀ edge ∈ PeriodicTile.edges spec.cellTiles[tile]!,
    edge.Holds p}

/-- Intersections of the edge half-planes defining a tile are convex. -/
theorem tileRegion_convex (spec : PeriodicSpec d) (tile : Nat) :
    Convex ℝ (spec.tileRegion tile) := by
  intro p hp q hq s t hs ht hst edge hedge
  have hpEdge := hp edge hedge
  have hqEdge := hq edge hedge
  have htranslate :
      s • p + t • q - edge.1.toPlane =
        s • (p - edge.1.toPlane) + t • (q - edge.1.toPlane) := by
    apply Prod.ext
    · simp
      linear_combination hst * edge.1.toPlane.1
    · simp
      linear_combination hst * edge.1.toPlane.2
  have hlinear :
      parallelogramDet (edge.2.toPlane - edge.1.toPlane)
          (s • p + t • q - edge.1.toPlane) =
        s * parallelogramDet (edge.2.toPlane - edge.1.toPlane)
          (p - edge.1.toPlane) +
        t * parallelogramDet (edge.2.toPlane - edge.1.toPlane)
          (q - edge.1.toPlane) := by
    rw [htranslate]
    simp [parallelogramDet]
    ring
  change 0 ≤ parallelogramDet
    (edge.2.toPlane - edge.1.toPlane)
    (s • p + t • q - edge.1.toPlane)
  rw [hlinear]
  exact add_nonneg (mul_nonneg hs hpEdge) (mul_nonneg ht hqEdge)

/-- The half-plane intersection for a tile translated by an exact point. -/
@[expose] noncomputable def tileRegionAt (spec : PeriodicSpec d)
    (tile : Nat) (offset : PointQ d) : Set (ℝ × ℝ) :=
  {p | ∀ edge ∈
    (PeriodicTile.edges spec.cellTiles[tile]!).map
      (HalfPlane.translate offset), edge.Holds p}

/-- Translating the base polygon translates its half-plane intersection. -/
theorem translate_tileRegion (spec : PeriodicSpec d) (tile : Nat)
    (offset : PointQ d) :
    translateRegion offset.toPlane (spec.tileRegion tile) =
      spec.tileRegionAt tile offset := by
  ext point
  rw [mem_translateRegion_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩ edge hedge
    obtain ⟨baseEdge, hbaseEdge, rfl⟩ := List.mem_map.mp hedge
    have hbase := hq baseEdge hbaseEdge
    exact (baseEdge.Holds_translate offset
      (offset.toPlane + q)).mpr (by simpa using hbase)
  · intro hpoint
    refine ⟨point - offset.toPlane, ?_, ?_⟩
    · intro edge hedge
      have htranslated :
          (edge.translate offset).Holds point := by
        apply hpoint
        exact List.mem_map.mpr ⟨edge, hedge, rfl⟩
      exact (edge.Holds_translate offset point).mp htranslated
    · simp

/-- A checked leaf's context inequalities imply that its point lies in the
claimed translated tile region. -/
theorem checkCover_leaf_sound (spec : PeriodicSpec d)
    (tile : Nat) (i j : Int) (context : List (HalfPlane d))
    (point : ℝ × ℝ)
    (hcheck : checkCover spec (.leaf tile i j) context = true)
    (hcontext : ∀ edge ∈ context, edge.Holds point)
    (hd : 0 < d) :
    tile < spec.cellTiles.size ∧
      point ∈ spec.tileRegionAt tile (spec.cellOffset i j) := by
  simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  refine ⟨hcheck.1, ?_⟩
  intro edge hedge
  have hall := hcheck.2
  simp only [List.all_eq_true] at hall
  exact HalfPlane.implied_sound hd context edge (hall edge hedge)
    point hcontext

/-- Soundness of the finite binary subdivision certificate. -/
theorem checkCover_sound (spec : PeriodicSpec d)
    (tree : CoverTree) (context : List (HalfPlane d))
    (point : ℝ × ℝ)
    (hcheck : checkCover spec tree context = true)
    (hcontext : ∀ edge ∈ context, edge.Holds point)
    (hd : 0 < d) :
    ∃ tile i j, tile < spec.cellTiles.size ∧
      point ∈ spec.tileRegionAt tile (spec.cellOffset i j) := by
  induction tree generalizing context point with
  | leaf tile i j =>
      obtain ⟨hvalid, htile⟩ := checkCover_leaf_sound
        spec tile i j context point hcheck hcontext hd
      exact ⟨tile, i, j, hvalid, htile⟩
  | split tile i j edge left right ihLeft ihRight =>
      simp only [checkCover, Bool.and_eq_true] at hcheck
      let line := (spec.tileEdges tile i j)[edge]!
      have hsplit :
          line.Holds point ∨ line.reverse.Holds point := by
        by_cases hside :
            0 ≤ parallelogramDet
              (line.2.toPlane - line.1.toPlane)
              (point - line.1.toPlane)
        · exact Or.inl hside
        · right
          have hnegative :
              parallelogramDet
                  (line.2.toPlane - line.1.toPlane)
                  (point - line.1.toPlane) < 0 :=
            lt_of_not_ge hside
          have hreverse :
              parallelogramDet
                  (line.1.toPlane - line.2.toPlane)
                  (point - line.2.toPlane) =
                -parallelogramDet
                  (line.2.toPlane - line.1.toPlane)
                  (point - line.1.toPlane) := by
            simp [parallelogramDet]
            ring
          rw [HalfPlane.Holds, HalfPlane.reverse, hreverse]
          exact le_of_lt (neg_pos.mpr hnegative)
      rcases hsplit with hleft | hright
      · have hctx : ∀ e ∈ line :: context, e.Holds point := by
          intro e he
          simp only [List.mem_cons] at he
          rcases he with he | he
          · simpa [line] using he ▸ hleft
          · exact hcontext e he
        exact ihLeft (line :: context) point hcheck.1 hctx
      · have hctx : ∀ e ∈ line.reverse :: context, e.Holds point := by
          intro e he
          simp only [List.mem_cons] at he
          rcases he with he | he
          · simpa [line] using he ▸ hright
          · exact hcontext e he
        exact ihRight (line.reverse :: context) point hcheck.2 hctx

/-- The vertex set of a tile, embedded in the real plane. -/
noncomputable def tileVertexSet (spec : PeriodicSpec d) (tile : Nat) :
    Set (ℝ × ℝ) :=
  Set.range fun i : Fin (spec.cellTiles[tile]!.vertices.size) =>
    (spec.cellTiles[tile]!.vertices[i.val]!).toPlane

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

/-- Membership in the cyclic edge list is equivalent to being one of its
indexed consecutive vertex pairs. -/
theorem PeriodicTile.mem_edges_iff {d : Int} (tile : PeriodicTile d)
    (edge : HalfPlane d) :
    edge ∈ PeriodicTile.edges tile ↔ ∃ i, i < tile.vertices.size ∧
      edge = (tile.vertices[i]!,
        tile.vertices[(i + 1) % tile.vertices.size]!) := by
  simp only [PeriodicTile.edges, List.mem_map, List.mem_range,
    Array.length_toList, Array.getElem!_toList]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

theorem convexCCW_size (spec : PeriodicSpec d)
    (hcheck : spec.convexCCW = true) (tile : Nat)
    (htile : tile < spec.cellTiles.size) :
    3 ≤ spec.cellTiles[tile]!.vertices.size := by
  simp only [PeriodicSpec.convexCCW, List.all_eq_true] at hcheck
  have hmem : spec.cellTiles[tile]! ∈ spec.cellTiles.toList := by
    rw [getElem!_pos spec.cellTiles tile htile]
    exact Array.getElem_mem_toList htile
  have htileCheck := hcheck _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htileCheck
  simpa only [Array.length_toList] using htileCheck.1

/-- `convexCCW` certifies that every vertex lies on or to the left of every
directed edge, strictly so unless it is an endpoint. -/
theorem convexCCW_side (spec : PeriodicSpec d)
    (hcheck : spec.convexCCW = true) (tile : Nat)
    (htile : tile < spec.cellTiles.size) (i j : Nat)
    (hi : i < spec.cellTiles[tile]!.vertices.size)
    (hj : j < spec.cellTiles[tile]!.vertices.size) (hd : 0 < d) :
    0 ≤ (HalfPlane.side
        (spec.cellTiles[tile]!.vertices[i]!,
          spec.cellTiles[tile]!.vertices[
            (i + 1) % spec.cellTiles[tile]!.vertices.size]!)
        spec.cellTiles[tile]!.vertices[j]!).toReal ∧
      (j ≠ i → j ≠ (i + 1) % spec.cellTiles[tile]!.vertices.size →
        0 < (HalfPlane.side
          (spec.cellTiles[tile]!.vertices[i]!,
            spec.cellTiles[tile]!.vertices[
              (i + 1) % spec.cellTiles[tile]!.vertices.size]!)
          spec.cellTiles[tile]!.vertices[j]!).toReal) := by
  simp only [PeriodicSpec.convexCCW, List.all_eq_true] at hcheck
  have hmem : spec.cellTiles[tile]! ∈ spec.cellTiles.toList := by
    rw [getElem!_pos spec.cellTiles tile htile]
    exact Array.getElem_mem_toList htile
  have htileCheck := hcheck _ hmem
  simp only [Bool.and_eq_true] at htileCheck
  have htileEdges := htileCheck.2
  simp only [List.all_eq_true] at htileEdges
  set vertices := spec.cellTiles[tile]!.vertices with hvertices
  have hedgeMem :
      ((vertices[i]!, vertices[(i + 1) % vertices.size]!), i) ∈
        (PeriodicTile.edges spec.cellTiles[tile]!).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp only [PeriodicTile.edges, ← hvertices, Array.length_toList,
      List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Array.getElem!_toList]
  have hcase := htileEdges _ hedgeMem j
    (List.mem_range.mpr (by simpa only [Array.length_toList] using hj))
  simp only [Array.length_toList, Array.getElem!_toList] at hcase
  by_cases hon : j = i ∨ j = (i + 1) % vertices.size
  · have hzero :
        HalfPlane.side (vertices[i]!, vertices[(i + 1) % vertices.size]!)
          vertices[j]! = QuadraticInt.zero := by
      have hif : (j == i || j == (i + 1) % vertices.size) = true := by
        simpa only [Bool.or_eq_true, beq_iff_eq] using hon
      rw [ite_eq_left_of_eq_true _ _ (eq_true hif)] at hcase
      exact beq_iff_eq.mp hcase
    rw [hzero]
    refine ⟨by simp [QuadraticInt.zero, QuadraticInt.toReal], ?_⟩
    intro h1 h2
    exact absurd hon (by tauto)
  · have hif : ¬(j == i || j == (i + 1) % vertices.size) = true := by
      simpa only [Bool.or_eq_true, beq_iff_eq] using hon
    rw [ite_eq_right_of_eq_false _ _ (eq_false hif)] at hcase
    have hreal := QuadraticInt.isPos_sound hd _ hcase
    exact ⟨hreal.le, fun _ _ => hreal⟩

/-- A point in a tile's edge half-planes is contained by all the edge lines. -/
theorem edge_halfplanes_to_real (spec : PeriodicSpec d)
    (tile : Nat) (point : ℝ × ℝ)
    (hpoint : point ∈ spec.tileRegion tile) :
    ∀ i, i < spec.cellTiles[tile]!.vertices.size →
      0 ≤ parallelogramDet
        ((spec.cellTiles[tile]!.vertices[(i + 1) %
          spec.cellTiles[tile]!.vertices.size]!).toPlane -
          (spec.cellTiles[tile]!.vertices[i]!).toPlane)
        (point - (spec.cellTiles[tile]!.vertices[i]!).toPlane) := by
  intro i hi
  have hheld := hpoint
    (spec.cellTiles[tile]!.vertices[i]!,
      spec.cellTiles[tile]!.vertices[(i + 1) %
        spec.cellTiles[tile]!.vertices.size]!)
    ((PeriodicTile.mem_edges_iff _ _).mpr ⟨i, hi, rfl⟩)
  simpa [HalfPlane.Holds, PointQ.toPlane_sub] using hheld

private theorem det_cycle (a b c : ℝ × ℝ) :
    parallelogramDet (b - a) (c - a) =
      parallelogramDet (c - b) (a - b) := by
  simp only [parallelogramDet, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The half-plane region of a checked convex counterclockwise polygon is
exactly the convex hull of its vertex set. -/
theorem tileRegion_eq_convexHull (spec : PeriodicSpec d)
    (tile : Nat) (hconvex : spec.convexCCW = true)
    (htile : tile < spec.cellTiles.size) (hd : 0 < d) :
    spec.tileRegion tile = convexHull ℝ (spec.tileVertexSet tile) := by
  have hsize := spec.convexCCW_size hconvex tile htile
  apply Set.Subset.antisymm
  · intro point hpoint
    have hedge := spec.edge_halfplanes_to_real tile point hpoint
    obtain ⟨k, hk1, hk2, hab, hbc, hca⟩ :=
      fan_triangle_of_edges
        (fun i => (spec.cellTiles[tile]!.vertices[i]!).toPlane)
        spec.cellTiles[tile]!.vertices.size hsize point hedge
    have hstrict := (spec.convexCCW_side hconvex tile htile k 0
      (by omega) (by omega) hd).2 (by omega)
      (by rw [Nat.mod_eq_of_lt hk2]; omega)
    rw [HalfPlane.side_toReal hd.le, Nat.mod_eq_of_lt hk2,
      ← det_cycle] at hstrict
    change (0 : ℝ) < parallelogramDet
      ((spec.cellTiles[tile]!.vertices[k]!).toPlane -
        (spec.cellTiles[tile]!.vertices[0]!).toPlane)
      ((spec.cellTiles[tile]!.vertices[k + 1]!).toPlane -
        (spec.cellTiles[tile]!.vertices[0]!).toPlane) at hstrict
    have htriangleOrient :
        (0 : ℝ) < parallelogramDet
          ((spec.cellTiles[tile]!.vertices[k]!).toPlane -
            (spec.cellTiles[tile]!.vertices[0]!).toPlane)
          ((spec.cellTiles[tile]!.vertices[k + 1]!).toPlane -
            (spec.cellTiles[tile]!.vertices[0]!).toPlane) := by
      simpa only [Int.cast_zero] using hstrict
    have hhull := triangleHalfPlane_mem_convexHull
      ((spec.cellTiles[tile]!.vertices[0]!).toPlane)
      ((spec.cellTiles[tile]!.vertices[k]!).toPlane)
      ((spec.cellTiles[tile]!.vertices[k + 1]!).toPlane)
      point htriangleOrient hab hbc hca
    refine convexHull_mono ?_ hhull
    rintro x (rfl | rfl | rfl)
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨k, by omega⟩, rfl⟩
    · exact ⟨⟨k + 1, hk2⟩, rfl⟩
  · refine convexHull_min ?_ (spec.tileRegion_convex tile)
    rintro _ ⟨j, rfl⟩ edge hedge
    obtain ⟨i, hi, rfl⟩ := (PeriodicTile.mem_edges_iff _ _).mp hedge
    have hside :=
      (spec.convexCCW_side hconvex tile htile i j hi j.isLt hd).1
    rwa [HalfPlane.side_toReal hd.le] at hside

/-- A lower supporting line parallel to the second basis vector bounds the
first lattice coordinate from below. -/
theorem HalfPlane.firstCoordinate_lower (u v anchor point : ℝ × ℝ)
    (hdet : 0 < parallelogramDet u v)
    (hside : 0 ≤ parallelogramDet (-v) (point - anchor)) :
    (parallelogramCoordinates u v anchor).1 ≤
      (parallelogramCoordinates u v point).1 := by
  have hcoord := parallelogramCoordinates_fst_sub_mul u v point anchor
    (ne_of_gt hdet)
  have hsideEq :
      parallelogramDet u v *
          ((parallelogramCoordinates u v point).1 -
            (parallelogramCoordinates u v anchor).1) =
        parallelogramDet (-v) (point - anchor) := by
    rw [hcoord]
    simp [parallelogramDet]
    ring
  by_contra hnot
  have hnegative :
      (parallelogramCoordinates u v point).1 -
        (parallelogramCoordinates u v anchor).1 < 0 := by
    linarith
  have hproduct := mul_neg_of_pos_of_neg hdet hnegative
  rw [hsideEq] at hproduct
  linarith

/-- An upper supporting line parallel to the second basis vector bounds the
first lattice coordinate from above. -/
theorem HalfPlane.firstCoordinate_upper (u v anchor point : ℝ × ℝ)
    (hdet : 0 < parallelogramDet u v)
    (hside : 0 ≤ parallelogramDet v (point - anchor)) :
    (parallelogramCoordinates u v point).1 ≤
      (parallelogramCoordinates u v anchor).1 := by
  have hcoord := parallelogramCoordinates_fst_sub_mul u v point anchor
    (ne_of_gt hdet)
  have hsideEq :
      parallelogramDet u v *
          ((parallelogramCoordinates u v anchor).1 -
            (parallelogramCoordinates u v point).1) =
        parallelogramDet v (point - anchor) := by
    calc
      _ = -(parallelogramDet u v *
          ((parallelogramCoordinates u v point).1 -
            (parallelogramCoordinates u v anchor).1)) := by ring
      _ = -parallelogramDet (point - anchor) v := by rw [hcoord]
      _ = parallelogramDet v (point - anchor) := by
        simp [parallelogramDet]
        ring
  by_contra hnot
  have hnegative :
      (parallelogramCoordinates u v anchor).1 -
        (parallelogramCoordinates u v point).1 < 0 := by
    linarith
  have hproduct := mul_neg_of_pos_of_neg hdet hnegative
  rw [hsideEq] at hproduct
  linarith

/-- A lower supporting line parallel to the first basis vector bounds the
second lattice coordinate from below. -/
theorem HalfPlane.secondCoordinate_lower (u v anchor point : ℝ × ℝ)
    (hdet : 0 < parallelogramDet u v)
    (hside : 0 ≤ parallelogramDet u (point - anchor)) :
    (parallelogramCoordinates u v anchor).2 ≤
      (parallelogramCoordinates u v point).2 := by
  have hcoord := parallelogramCoordinates_snd_sub_mul u v point anchor
    (ne_of_gt hdet)
  have hsideEq :
      parallelogramDet u v *
          ((parallelogramCoordinates u v point).2 -
            (parallelogramCoordinates u v anchor).2) =
        parallelogramDet u (point - anchor) := hcoord
  by_contra hnot
  have hnegative :
      (parallelogramCoordinates u v point).2 -
        (parallelogramCoordinates u v anchor).2 < 0 := by
    linarith
  have hproduct := mul_neg_of_pos_of_neg hdet hnegative
  rw [hsideEq] at hproduct
  linarith

/-- An upper supporting line parallel to the first basis vector bounds the
second lattice coordinate from above. -/
theorem HalfPlane.secondCoordinate_upper (u v anchor point : ℝ × ℝ)
    (hdet : 0 < parallelogramDet u v)
    (hside : 0 ≤ parallelogramDet (-u) (point - anchor)) :
    (parallelogramCoordinates u v point).2 ≤
      (parallelogramCoordinates u v anchor).2 := by
  have hcoord := parallelogramCoordinates_snd_sub_mul u v point anchor
    (ne_of_gt hdet)
  have hsideEq :
      parallelogramDet u v *
          ((parallelogramCoordinates u v anchor).2 -
            (parallelogramCoordinates u v point).2) =
        parallelogramDet (-u) (point - anchor) := by
    calc
      _ = -(parallelogramDet u v *
          ((parallelogramCoordinates u v point).2 -
            (parallelogramCoordinates u v anchor).2)) := by ring
      _ = -parallelogramDet u (point - anchor) := by rw [hcoord]
      _ = parallelogramDet (-u) (point - anchor) := by
        simp [parallelogramDet]
        ring
  by_contra hnot
  have hnegative :
      (parallelogramCoordinates u v anchor).2 -
        (parallelogramCoordinates u v point).2 < 0 := by
    linarith
  have hproduct := mul_neg_of_pos_of_neg hdet hnegative
  rw [hsideEq] at hproduct
  linarith

/-- Soundness of one exact separating-line certificate for tile interiors. -/
theorem separated_sound (spec : PeriodicSpec d)
    (first second : Nat) (di dj : Int)
    (hcheck : spec.separated first second di dj = true)
    (hd : 0 < d) :
    Disjoint (interior (spec.tileRegion first))
      (interior (translateRegion
        (spec.cellOffset di dj).toPlane (spec.tileRegion second))) := by
  simp only [PeriodicSpec.separated, List.any_eq_true,
    Bool.and_eq_true] at hcheck
  obtain ⟨edge, hedge, hlength, himplied⟩ := hcheck
  let normal := edge.2.toPlane - edge.1.toPlane
  let anchor := edge.1.toPlane
  have hlengthReal : 0 <
      (edge.2 - edge.1).squaredLength.toReal :=
    QuadraticInt.isPos_sound hd
      ((edge.2 - edge.1).squaredLength) hlength
  have hnormal : normal ≠ 0 := by
    intro hzero
    have hsum :=
      PointQ.squaredLength_toReal hd.le (edge.2 - edge.1)
    have hzero' : (edge.2 - edge.1).toPlane = 0 := by
      simpa [normal, hzero] using
        (PointQ.toPlane_sub edge.2 edge.1)
    rw [hzero'] at hsum
    simp at hsum
    linarith
  have hfirstSide : ∀ point ∈ spec.tileRegion first,
      0 ≤ parallelogramDet normal (point - anchor) := by
    intro point hpoint
    have hpoint := hpoint edge hedge
    simpa [HalfPlane.Holds, normal, anchor] using hpoint
  have hsecondSide : ∀ point ∈
      translateRegion (spec.cellOffset di dj).toPlane
        (spec.tileRegion second),
      0 ≤ parallelogramDet (-normal) (point - edge.2.toPlane) := by
    intro point hpoint
    have hregion : point ∈ spec.tileRegionAt second
        (spec.cellOffset di dj) := by
      rw [← spec.translate_tileRegion second (spec.cellOffset di dj)]
      exact hpoint
    have hcontext : ∀ line ∈ spec.tileEdges second di dj,
        line.Holds point := by
      intro line hline
      exact hregion line hline
    have himplied' := HalfPlane.implied_sound hd
      (spec.tileEdges second di dj) edge.reverse himplied point hcontext
    simpa [HalfPlane.Holds, HalfPlane.reverse, normal, anchor] using himplied'
  apply Set.disjoint_left.mpr
  intro point hfirst hsecond
  have hpositive := interior_subset_strict_halfPlane normal anchor hnormal
    (spec.tileRegion first) hfirstSide hfirst
  have hreverse := hsecondSide point (interior_subset hsecond)
  have hreverseSide :
      parallelogramDet (-normal) (point - edge.2.toPlane) =
        -parallelogramDet normal (point - anchor) := by
    simp [normal, anchor, parallelogramDet]
    ring
  rw [hreverseSide] at hreverse
  linarith

/-- Extract the checked nearby-pair disjunction for valid tile indices. -/
theorem windowSeparated_pair_sound (spec : PeriodicSpec d)
    (hcheck : spec.windowSeparated = true)
    (first second : Nat) (di dj : Int)
    (hfirst : first < spec.cellTiles.size)
    (hsecond : second < spec.cellTiles.size)
    (hdi : di ∈ ([-1, 0, 1] : List Int))
    (hdj : dj ∈ ([-1, 0, 1] : List Int)) :
    (first = second ∧ di = 0 ∧ dj = 0) ∨
      spec.separated first second di dj = true ∨
      spec.separated second first (-di) (-dj) = true := by
  simp only [PeriodicSpec.windowSeparated, List.all_eq_true] at hcheck
  have hcase := hcheck first (List.mem_range.mpr hfirst)
    second (List.mem_range.mpr hsecond) di hdi dj hdj
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcase
  rcases hcase with hpair | hrev
  · rcases hpair with hsame | hsep
    · rcases hsame with ⟨⟨hsame, hzeroI⟩, hzeroJ⟩
      exact Or.inl ⟨hsame, hzeroI, hzeroJ⟩
    · exact Or.inr (Or.inl hsep)
  · exact Or.inr (Or.inr hrev)

/-- The support-line portion of a strip certificate bounds every point of
each tile in lattice coordinates. -/
theorem stripBounded_tile_coordinate_bounds (spec : PeriodicSpec d)
    (aLo aHi bLo bHi : PointQ d)
    (hcheck : spec.stripBounded aLo aHi bLo bHi = true)
    (tile : Nat) (htile : tile < spec.cellTiles.size)
    (point : ℝ × ℝ) (hpoint : point ∈ spec.tileRegion tile)
    (hd : 0 < d) :
    (parallelogramCoordinates spec.latticeU.toPlane
      spec.latticeV.toPlane aLo.toPlane).1 ≤
        (parallelogramCoordinates spec.latticeU.toPlane
          spec.latticeV.toPlane point).1 ∧
      (parallelogramCoordinates spec.latticeU.toPlane
        spec.latticeV.toPlane point).1 ≤
        (parallelogramCoordinates spec.latticeU.toPlane
          spec.latticeV.toPlane aHi.toPlane).1 ∧
      (parallelogramCoordinates spec.latticeU.toPlane
        spec.latticeV.toPlane bLo.toPlane).2 ≤
        (parallelogramCoordinates spec.latticeU.toPlane
          spec.latticeV.toPlane point).2 ∧
      (parallelogramCoordinates spec.latticeU.toPlane
        spec.latticeV.toPlane point).2 ≤
        (parallelogramCoordinates spec.latticeU.toPlane
          spec.latticeV.toPlane bHi.toPlane).2 := by
  simp only [PeriodicSpec.stripBounded, Bool.and_eq_true] at hcheck
  have hdet :
      0 < parallelogramDet spec.latticeU.toPlane spec.latticeV.toPlane := by
    have hpos := QuadraticInt.isPos_sound hd
      (spec.latticeU.cross spec.latticeV) hcheck.1.1.1
    rw [PointQ.cross_toReal hd.le] at hpos
    exact hpos
  have hall := hcheck.2
  simp only [List.all_eq_true] at hall
  have htilechecks := hall tile (List.mem_range.mpr htile)
  simp only [Bool.and_eq_true] at htilechecks
  have himpAlo := HalfPlane.implied_sound hd
    (PeriodicTile.edges spec.cellTiles[tile]!)
    (aLo, aLo - spec.latticeV) htilechecks.1.1.1 point hpoint
  have himpAhi := HalfPlane.implied_sound hd
    (PeriodicTile.edges spec.cellTiles[tile]!)
    (aHi, aHi + spec.latticeV) htilechecks.1.1.2 point hpoint
  have himpBlo := HalfPlane.implied_sound hd
    (PeriodicTile.edges spec.cellTiles[tile]!)
    (bLo, bLo + spec.latticeU) htilechecks.1.2 point hpoint
  have himpBhi := HalfPlane.implied_sound hd
    (PeriodicTile.edges spec.cellTiles[tile]!)
    (bHi, bHi - spec.latticeU) htilechecks.2 point hpoint
  have hAlo : 0 ≤ parallelogramDet
      (-spec.latticeV.toPlane) (point - aLo.toPlane) := by
    change 0 ≤ parallelogramDet
      ((aLo - spec.latticeV).toPlane - aLo.toPlane)
      (point - aLo.toPlane) at himpAlo
    rw [PointQ.toPlane_sub] at himpAlo
    have hnormal :
        aLo.toPlane - spec.latticeV.toPlane - aLo.toPlane =
          -spec.latticeV.toPlane := by abel
    rw [hnormal] at himpAlo
    exact himpAlo
  have hAhi : 0 ≤ parallelogramDet
      spec.latticeV.toPlane (point - aHi.toPlane) := by
    change 0 ≤ parallelogramDet
      ((aHi + spec.latticeV).toPlane - aHi.toPlane)
      (point - aHi.toPlane) at himpAhi
    rw [PointQ.toPlane_add] at himpAhi
    have hnormal :
        aHi.toPlane + spec.latticeV.toPlane - aHi.toPlane =
          spec.latticeV.toPlane := by abel
    rw [hnormal] at himpAhi
    exact himpAhi
  have hBlo : 0 ≤ parallelogramDet
      spec.latticeU.toPlane (point - bLo.toPlane) := by
    change 0 ≤ parallelogramDet
      ((bLo + spec.latticeU).toPlane - bLo.toPlane)
      (point - bLo.toPlane) at himpBlo
    rw [PointQ.toPlane_add] at himpBlo
    have hnormal :
        bLo.toPlane + spec.latticeU.toPlane - bLo.toPlane =
          spec.latticeU.toPlane := by abel
    rw [hnormal] at himpBlo
    exact himpBlo
  have hBhi : 0 ≤ parallelogramDet
      (-spec.latticeU.toPlane) (point - bHi.toPlane) := by
    change 0 ≤ parallelogramDet
      ((bHi - spec.latticeU).toPlane - bHi.toPlane)
      (point - bHi.toPlane) at himpBhi
    rw [PointQ.toPlane_sub] at himpBhi
    have hnormal :
        bHi.toPlane - spec.latticeU.toPlane - bHi.toPlane =
          -spec.latticeU.toPlane := by abel
    rw [hnormal] at himpBhi
    exact himpBhi
  exact ⟨HalfPlane.firstCoordinate_lower _ _ _ _ hdet hAlo,
    HalfPlane.firstCoordinate_upper _ _ _ _ hdet hAhi,
    HalfPlane.secondCoordinate_lower _ _ _ _ hdet hBlo,
    HalfPlane.secondCoordinate_upper _ _ _ _ hdet hBhi⟩

/-- The strict width checks in a strip certificate make the coordinate
intervals narrower than two lattice cells. -/
theorem stripBounded_widths_lt_two (spec : PeriodicSpec d)
    (aLo aHi bLo bHi : PointQ d)
    (hcheck : spec.stripBounded aLo aHi bLo bHi = true)
    (hd : 0 < d) :
    (parallelogramCoordinates spec.latticeU.toPlane
      spec.latticeV.toPlane aHi.toPlane).1 -
        (parallelogramCoordinates spec.latticeU.toPlane
          spec.latticeV.toPlane aLo.toPlane).1 < 2 ∧
      (parallelogramCoordinates spec.latticeU.toPlane
        spec.latticeV.toPlane bHi.toPlane).2 -
        (parallelogramCoordinates spec.latticeU.toPlane
          spec.latticeV.toPlane bLo.toPlane).2 < 2 := by
  simp only [PeriodicSpec.stripBounded, Bool.and_eq_true] at hcheck
  have hdet :
      0 < parallelogramDet spec.latticeU.toPlane spec.latticeV.toPlane := by
    have hpos := QuadraticInt.isPos_sound hd
      (spec.latticeU.cross spec.latticeV) hcheck.1.1.1
    rw [PointQ.cross_toReal hd.le] at hpos
    exact hpos
  have hwidthA : 0 <
      ((spec.latticeU.cross spec.latticeV) +
        (spec.latticeU.cross spec.latticeV) -
          (aHi - aLo).cross spec.latticeV).toReal := by
    exact QuadraticInt.isPos_sound hd _ hcheck.1.1.2
  have hwidthB : 0 <
      ((spec.latticeU.cross spec.latticeV) +
        (spec.latticeU.cross spec.latticeV) -
          spec.latticeU.cross (bHi - bLo)).toReal := by
    exact QuadraticInt.isPos_sound hd _ hcheck.1.2
  change 0 < (QuadraticInt.sub
    (QuadraticInt.add (spec.latticeU.cross spec.latticeV)
      (spec.latticeU.cross spec.latticeV))
    ((aHi - aLo).cross spec.latticeV)).toReal at hwidthA
  change 0 < (QuadraticInt.sub
    (QuadraticInt.add (spec.latticeU.cross spec.latticeV)
      (spec.latticeU.cross spec.latticeV))
    (spec.latticeU.cross (bHi - bLo))).toReal at hwidthB
  rw [QuadraticInt.toReal_sub, QuadraticInt.toReal_add,
    PointQ.cross_toReal hd.le, PointQ.cross_toReal hd.le] at hwidthA
  rw [QuadraticInt.toReal_sub, QuadraticInt.toReal_add,
    PointQ.cross_toReal hd.le, PointQ.cross_toReal hd.le] at hwidthB
  have hcoordA := parallelogramCoordinates_fst_sub_mul
    spec.latticeU.toPlane spec.latticeV.toPlane aHi.toPlane aLo.toPlane
      (ne_of_gt hdet)
  have hcoordB := parallelogramCoordinates_snd_sub_mul
    spec.latticeU.toPlane spec.latticeV.toPlane bHi.toPlane bLo.toPlane
      (ne_of_gt hdet)
  have hdiffA :
      parallelogramDet (aHi - aLo).toPlane spec.latticeV.toPlane =
        parallelogramDet (aHi.toPlane - aLo.toPlane)
          spec.latticeV.toPlane := by
    rw [PointQ.toPlane_sub]
  have hdiffB :
      parallelogramDet spec.latticeU.toPlane (bHi - bLo).toPlane =
        parallelogramDet spec.latticeU.toPlane
          (bHi.toPlane - bLo.toPlane) := by
    rw [PointQ.toPlane_sub]
  rw [hdiffA] at hwidthA
  rw [hdiffB] at hwidthB
  have hboundA :
      0 < 2 * parallelogramDet spec.latticeU.toPlane
          spec.latticeV.toPlane -
        parallelogramDet spec.latticeU.toPlane spec.latticeV.toPlane *
          ((parallelogramCoordinates spec.latticeU.toPlane
            spec.latticeV.toPlane aHi.toPlane).1 -
           (parallelogramCoordinates spec.latticeU.toPlane
            spec.latticeV.toPlane aLo.toPlane).1) := by
    nlinarith
  have hboundB :
      0 < 2 * parallelogramDet spec.latticeU.toPlane
          spec.latticeV.toPlane -
        parallelogramDet spec.latticeU.toPlane spec.latticeV.toPlane *
          ((parallelogramCoordinates spec.latticeU.toPlane
            spec.latticeV.toPlane bHi.toPlane).2 -
           (parallelogramCoordinates spec.latticeU.toPlane
            spec.latticeV.toPlane bLo.toPlane).2) := by
    nlinarith
  constructor
  · by_contra hnot
    have hge : 2 ≤
        (parallelogramCoordinates spec.latticeU.toPlane
          spec.latticeV.toPlane aHi.toPlane).1 -
          (parallelogramCoordinates spec.latticeU.toPlane
            spec.latticeV.toPlane aLo.toPlane).1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hge hdet.le
    linarith
  · by_contra hnot
    have hge : 2 ≤
        (parallelogramCoordinates spec.latticeU.toPlane
          spec.latticeV.toPlane bHi.toPlane).2 -
          (parallelogramCoordinates spec.latticeU.toPlane
            spec.latticeV.toPlane bLo.toPlane).2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hge hdet.le
    linarith

/-- If two base tile regions intersect after a lattice translation, their
relative cell offset is one of the nine checked nearby offsets. -/
theorem stripBounded_intersection_offset_near (spec : PeriodicSpec d)
    (aLo aHi bLo bHi : PointQ d)
    (hcheck : spec.stripBounded aLo aHi bLo bHi = true)
    (first second : Nat)
    (hfirst : first < spec.cellTiles.size)
    (hsecond : second < spec.cellTiles.size)
    (di dj : Int) (point : ℝ × ℝ)
    (hfirstPoint : point ∈ spec.tileRegion first)
    (hsecondPoint : point ∈ translateRegion
      (spec.cellOffset di dj).toPlane (spec.tileRegion second))
    (hd : 0 < d) :
    di ∈ ([-1, 0, 1] : List Int) ∧
      dj ∈ ([-1, 0, 1] : List Int) := by
  have hdet :
      0 < parallelogramDet spec.latticeU.toPlane spec.latticeV.toPlane := by
    simp only [PeriodicSpec.stripBounded, Bool.and_eq_true] at hcheck
    have hpos := QuadraticInt.isPos_sound hd
      (spec.latticeU.cross spec.latticeV) hcheck.1.1.1
    rw [PointQ.cross_toReal hd.le] at hpos
    exact hpos
  have hwidth :=
    spec.stripBounded_widths_lt_two aLo aHi bLo bHi hcheck hd
  obtain ⟨otherPoint, hotherPoint, htranslate⟩ :=
    (mem_translateRegion_iff (spec.cellOffset di dj).toPlane point
      (spec.tileRegion second)).mp hsecondPoint
  have hfirstBounds :=
    spec.stripBounded_tile_coordinate_bounds aLo aHi bLo bHi hcheck
      first hfirst point hfirstPoint hd
  have hsecondBounds :=
    spec.stripBounded_tile_coordinate_bounds aLo aHi bLo bHi hcheck
      second hsecond otherPoint hotherPoint hd
  have hoffset :
      parallelogramCoordinates spec.latticeU.toPlane
        spec.latticeV.toPlane (spec.cellOffset di dj).toPlane =
        ((di : ℝ), (dj : ℝ)) := by
    rw [spec.cellOffset_toPlane]
    simpa [integerCoordinateShift] using
      (parallelogramCoordinates_latticeShift spec.latticeU.toPlane
        spec.latticeV.toPlane (ne_of_gt hdet) (di, dj))
  have hcoords :
      parallelogramCoordinates spec.latticeU.toPlane
        spec.latticeV.toPlane point =
        ((di : ℝ), (dj : ℝ)) +
          parallelogramCoordinates spec.latticeU.toPlane
            spec.latticeV.toPlane otherPoint := by
    rw [← htranslate]
    rw [parallelogramCoordinates_add, hoffset]
  have hdiEq : (di : ℝ) =
      (parallelogramCoordinates spec.latticeU.toPlane
        spec.latticeV.toPlane point).1 -
      (parallelogramCoordinates spec.latticeU.toPlane
        spec.latticeV.toPlane otherPoint).1 := by
    have hfst := congrArg Prod.fst hcoords
    simp only [Prod.fst_add] at hfst
    linarith
  have hdjEq : (dj : ℝ) =
      (parallelogramCoordinates spec.latticeU.toPlane
        spec.latticeV.toPlane point).2 -
      (parallelogramCoordinates spec.latticeU.toPlane
        spec.latticeV.toPlane otherPoint).2 := by
    have hsnd := congrArg Prod.snd hcoords
    simp only [Prod.snd_add] at hsnd
    linarith
  have hdiUpper : (di : ℝ) < 2 := by
    rw [hdiEq]
    have hUpper := hfirstBounds.2.1
    have hLower := hsecondBounds.1
    linarith [hwidth.1]
  have hdiLower : -2 < (di : ℝ) := by
    rw [hdiEq]
    have hUpper := hsecondBounds.2.1
    have hLower := hfirstBounds.1
    linarith [hwidth.1]
  have hdjUpper : (dj : ℝ) < 2 := by
    rw [hdjEq]
    have hUpper := hfirstBounds.2.2.2
    have hLower := hsecondBounds.2.2.1
    linarith [hwidth.2]
  have hdjLower : -2 < (dj : ℝ) := by
    rw [hdjEq]
    have hUpper := hsecondBounds.2.2.2
    have hLower := hfirstBounds.2.2.1
    linarith [hwidth.2]
  have hdiIntUpper : di < 2 := by exact_mod_cast hdiUpper
  have hdiIntLower : -2 < di := by exact_mod_cast hdiLower
  have hdjIntUpper : dj < 2 := by exact_mod_cast hdjUpper
  have hdjIntLower : -2 < dj := by exact_mod_cast hdjLower
  constructor <;> simp only [List.mem_cons] <;> omega

/-- Every point of the real fundamental parallelogram satisfies the exact
checker lines for its four boundary sides. -/
theorem cellEdges_hold_of_latticeParallelogram (spec : PeriodicSpec d)
    {point : ℝ × ℝ}
    (hdet : 0 < parallelogramDet spec.latticeU.toPlane spec.latticeV.toPlane)
    (hpoint : point ∈ latticeParallelogram spec.latticeU.toPlane
      spec.latticeV.toPlane (ne_of_gt hdet)) :
    ∀ edge ∈ spec.cellEdges, edge.Holds point := by
  let u := spec.latticeU.toPlane
  let v := spec.latticeV.toPlane
  have hu : spec.latticeU.toPlane = u := rfl
  have hv : spec.latticeV.toPlane = v := rfl
  have hzero : (PointQ.zero : PointQ d).toPlane = (0 : ℝ × ℝ) := by
    ext <;> simp [PointQ.toPlane, PointQ.zero, QuadraticInt.zero,
      QuadraticInt.toReal]
  have hcoords := (mem_latticeParallelogram_iff u v (ne_of_gt hdet) point).mp hpoint
  let a := (parallelogramCoordinates u v point).1
  let b := (parallelogramCoordinates u v point).2
  have ha0 : 0 ≤ a := hcoords.1
  have ha1 : a ≤ 1 := hcoords.2.1
  have hb0 : 0 ≤ b := hcoords.2.2.1
  have hb1 : b ≤ 1 := hcoords.2.2.2
  have hrepr : point = a • u + b • v := by
    simpa [a, b, parallelogramPoint] using
      (parallelogramPoint_coordinates u v (ne_of_gt hdet) point).symm
  have hsideU : parallelogramDet u point =
      b * parallelogramDet u v := by
    rw [hrepr]
    simp [parallelogramDet]
    ring
  have hsideV : parallelogramDet v point =
      -a * parallelogramDet u v := by
    rw [hrepr]
    simp [parallelogramDet]
    ring
  have hsideFromU : parallelogramDet v (point - u) =
      (1 - a) * parallelogramDet u v := by
    rw [hrepr]
    simp [parallelogramDet]
    ring
  have hsideFromUV : parallelogramDet u (point - (u + v)) =
      (b - 1) * parallelogramDet u v := by
    rw [hrepr]
    simp [parallelogramDet]
    ring
  intro edge hedge
  simp only [PeriodicSpec.cellEdges, List.mem_cons, List.mem_nil_iff,
    or_false] at hedge
  rcases hedge with rfl | rfl | rfl | rfl
  · change 0 ≤ parallelogramDet
      (spec.latticeU.toPlane - (PointQ.zero : PointQ d).toPlane)
      (point - (PointQ.zero : PointQ d).toPlane)
    rw [hzero, sub_zero, sub_zero, hu, hsideU]
    exact mul_nonneg hb0 hdet.le
  · change 0 ≤ parallelogramDet
      ((spec.latticeU + spec.latticeV).toPlane -
        spec.latticeU.toPlane)
      (point - spec.latticeU.toPlane)
    rw [PointQ.toPlane_add, hu, hv, add_sub_cancel_left, hsideFromU]
    exact mul_nonneg (by linarith) hdet.le
  · change 0 ≤ parallelogramDet
      (spec.latticeV.toPlane -
        (spec.latticeU + spec.latticeV).toPlane)
      (point - (spec.latticeU + spec.latticeV).toPlane)
    rw [PointQ.toPlane_add, hu, hv]
    rw [show v - (u + v) = -u by abel]
    rw [show parallelogramDet (-u) (point - (u + v)) =
      -parallelogramDet u (point - (u + v)) by
        simp [parallelogramDet]; ring]
    rw [hsideFromUV]
    have hsign : 0 ≤ (1 - b) * parallelogramDet u v :=
      mul_nonneg (by linarith) hdet.le
    nlinarith
  · change 0 ≤ parallelogramDet
      ((PointQ.zero : PointQ d).toPlane - spec.latticeV.toPlane)
      (point - spec.latticeV.toPlane)
    rw [hzero, hv, zero_sub]
    rw [show parallelogramDet (-v) (point - v) =
      a * parallelogramDet u v by
        rw [hrepr]
        simp [parallelogramDet]
        ring]
    exact mul_nonneg ha0 hdet.le

/-- The four exact certificates establish whole-plane coverage and
pairwise-disjoint interiors for a finite periodic specification. -/
theorem tiles_plane_of_checks (spec : PeriodicSpec d) (hd : 0 < d)
    (tree : CoverTree) (aLo aHi bLo bHi : PointQ d)
    (hcoverCheck : spec.checkCover tree spec.cellEdges = true)
    (hseparationCheck : spec.windowSeparated = true)
    (hstripCheck : spec.stripBounded aLo aHi bLo bHi = true) :
    CoversSpace
        (fundamentalCellCopies spec.latticeU.toPlane spec.latticeV.toPlane
          (fun tile : Fin spec.cellTiles.size => spec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies spec.latticeU.toPlane spec.latticeV.toPlane
          (fun tile : Fin spec.cellTiles.size => spec.tileRegion tile.val)) := by
  have hstrip := hstripCheck
  simp only [PeriodicSpec.stripBounded, Bool.and_eq_true] at hstrip
  have hdet :
      0 < parallelogramDet spec.latticeU.toPlane spec.latticeV.toPlane := by
    have hpositive := QuadraticInt.isPos_sound hd
      (spec.latticeU.cross spec.latticeV) hstrip.1.1.1
    rw [PointQ.cross_toReal hd.le] at hpositive
    exact hpositive
  have hdetNe :
      parallelogramDet spec.latticeU.toPlane spec.latticeV.toPlane ≠ 0 :=
    ne_of_gt hdet
  have hcellPlane := latticeParallelogram_translates_tile_plane
    spec.latticeU.toPlane spec.latticeV.toPlane hdetNe
  have hcellCover :
      ∀ point, point ∈ latticeParallelogram spec.latticeU.toPlane
        spec.latticeV.toPlane hdetNe →
        ∃ ki : (ℤ × ℤ) × Fin spec.cellTiles.size,
          point ∈ fundamentalCellCopies spec.latticeU.toPlane
            spec.latticeV.toPlane
            (fun tile : Fin spec.cellTiles.size => spec.tileRegion tile.val) ki := by
    intro point hpoint
    have hcontext :=
      spec.cellEdges_hold_of_latticeParallelogram hdet hpoint
    obtain ⟨tile, i, j, htile, hregion⟩ :=
      spec.checkCover_sound tree spec.cellEdges point hcoverCheck
        hcontext hd
    rw [← spec.translate_tileRegion tile (spec.cellOffset i j)] at hregion
    have hoffset := spec.cellOffset_toPlane i j
    refine ⟨((i, j), ⟨tile, htile⟩), ?_⟩
    simpa [fundamentalCellCopies, hoffset] using hregion
  have hrelative :
      ∀ (first second : Fin spec.cellTiles.size) (kl : ℤ × ℤ),
        kl ≠ (0, 0) ∨ first ≠ second →
        Disjoint (interior (spec.tileRegion first.val))
          (interior (translateRegion
            (latticeShift spec.latticeU.toPlane spec.latticeV.toPlane kl)
            (spec.tileRegion second.val))) := by
    intro first second kl hne
    rcases kl with ⟨di, dj⟩
    apply Set.disjoint_left.mpr
    intro point hfirst hsecond
    have hoffset := spec.cellOffset_toPlane di dj
    have hfirstRegion : point ∈ spec.tileRegion first.val :=
      interior_subset hfirst
    have hsecondRegion : point ∈ translateRegion
        (spec.cellOffset di dj).toPlane
        (spec.tileRegion second.val) :=
      by rw [hoffset]; exact interior_subset hsecond
    obtain ⟨hdi, hdj⟩ :=
      spec.stripBounded_intersection_offset_near aLo aHi bLo bHi
        hstripCheck first.val second.val first.isLt second.isLt di dj point
        hfirstRegion hsecondRegion hd
    rcases spec.windowSeparated_pair_sound hseparationCheck
        first.val second.val di dj first.isLt second.isLt hdi hdj with
      hsame | hseparated | hseparatedReverse
    · obtain ⟨htile, hdiZero, hdjZero⟩ := hsame
      have hshift : (di, dj) = (0, 0) := Prod.ext hdiZero hdjZero
      have htiles : first = second := Fin.ext htile
      exact False.elim (hne.elim
        (fun hneShift => hneShift hshift)
        (fun hneTiles => hneTiles htiles))
    · exact (Set.disjoint_left.mp
        (spec.separated_sound first.val second.val di dj hseparated hd))
        hfirst (by rw [hoffset]; exact hsecond)
    · have hnegativeOffset :
          (spec.cellOffset (-di) (-dj)).toPlane =
            -(spec.cellOffset di dj).toPlane := by
        rw [spec.cellOffset_toPlane, spec.cellOffset_toPlane]
        simp [latticeShift]
        abel
      have hreverse := spec.separated_sound second.val first.val
        (-di) (-dj) hseparatedReverse hd
      rw [hnegativeOffset] at hreverse
      exact (Set.disjoint_left.mp
        (disjoint_interior_translateRegion_reverse
          (spec.cellOffset di dj).toPlane (spec.tileRegion first.val)
          (spec.tileRegion second.val) hreverse))
        hfirst (by rw [hoffset]; exact hsecond)
  exact fundamentalCell_cover_lifts spec.latticeU.toPlane
    spec.latticeV.toPlane
    (latticeParallelogram spec.latticeU.toPlane spec.latticeV.toPlane hdetNe)
    (fun tile : Fin spec.cellTiles.size => spec.tileRegion tile.val)
    hcellPlane.1 hcellCover hrelative

/-- Certificates on the exchanged basis prove the same tiling on the
specification's original lattice basis. -/
theorem tiles_plane_of_swapped_checks (spec : PeriodicSpec d) (hd : 0 < d)
    (tree : CoverTree) (aLo aHi bLo bHi : PointQ d)
    (hcoverCheck :
      spec.swapBasis.checkCover tree spec.swapBasis.cellEdges = true)
    (hseparationCheck : spec.swapBasis.windowSeparated = true)
    (hstripCheck :
      spec.swapBasis.stripBounded aLo aHi bLo bHi = true) :
    CoversSpace
        (fundamentalCellCopies spec.latticeU.toPlane spec.latticeV.toPlane
          (fun tile : Fin spec.cellTiles.size => spec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies spec.latticeU.toPlane spec.latticeV.toPlane
          (fun tile : Fin spec.cellTiles.size => spec.tileRegion tile.val)) := by
  have hswapped := spec.swapBasis.tiles_plane_of_checks hd tree aLo aHi bLo
    bHi hcoverCheck hseparationCheck hstripCheck
  change CoversSpace
      (fundamentalCellCopies spec.latticeV.toPlane spec.latticeU.toPlane
        (fun tile : Fin spec.cellTiles.size => spec.tileRegion tile.val)) ∧
    InteriorsPairwiseDisjointIn
      (fundamentalCellCopies spec.latticeV.toPlane spec.latticeU.toPlane
        (fun tile : Fin spec.cellTiles.size => spec.tileRegion tile.val)) at hswapped
  exact fundamentalCellCopies_swap_tiles_plane spec.latticeU.toPlane
    spec.latticeV.toPlane
    (fun tile : Fin spec.cellTiles.size => spec.tileRegion tile.val) hswapped

/-- The exact vertex polygons have the same whole-plane tiling properties as
their certified half-plane regions. -/
theorem polygons_tile_plane_of_checks (spec : PeriodicSpec d)
    (hd : 0 < d) (tree : CoverTree) (aLo aHi bLo bHi : PointQ d)
    (hcover : spec.checkCover tree spec.cellEdges = true)
    (hseparated : spec.windowSeparated = true)
    (hstrip : spec.stripBounded aLo aHi bLo bHi = true)
    (hconvex : spec.convexCCW = true) :
    CoversSpace
        (fundamentalCellCopies spec.latticeU.toPlane spec.latticeV.toPlane
          (fun tile : Fin spec.cellTiles.size =>
            convexHull ℝ (spec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies spec.latticeU.toPlane spec.latticeV.toPlane
          (fun tile : Fin spec.cellTiles.size =>
            convexHull ℝ (spec.tileVertexSet tile.val))) := by
  have htiling := spec.tiles_plane_of_checks hd tree aLo aHi bLo bHi
    hcover hseparated hstrip
  have hregions :
      (fun tile : Fin spec.cellTiles.size => spec.tileRegion tile.val) =
        (fun tile : Fin spec.cellTiles.size =>
          convexHull ℝ (spec.tileVertexSet tile.val)) := by
    funext tile
    exact spec.tileRegion_eq_convexHull tile.val hconvex tile.isLt hd
  simpa only [hregions] using htiling

/-- The exact vertex polygons tile the plane when the certificates are given
on the exchanged lattice basis. -/
theorem polygons_tile_plane_of_swapped_checks (spec : PeriodicSpec d)
    (hd : 0 < d) (tree : CoverTree) (aLo aHi bLo bHi : PointQ d)
    (hcover : spec.swapBasis.checkCover tree spec.swapBasis.cellEdges = true)
    (hseparated : spec.swapBasis.windowSeparated = true)
    (hstrip : spec.swapBasis.stripBounded aLo aHi bLo bHi = true)
    (hconvex : spec.convexCCW = true) :
    CoversSpace
        (fundamentalCellCopies spec.latticeU.toPlane spec.latticeV.toPlane
          (fun tile : Fin spec.cellTiles.size =>
            convexHull ℝ (spec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies spec.latticeU.toPlane spec.latticeV.toPlane
          (fun tile : Fin spec.cellTiles.size =>
            convexHull ℝ (spec.tileVertexSet tile.val))) := by
  have hswapped := spec.swapBasis.polygons_tile_plane_of_checks hd tree
    aLo aHi bLo bHi hcover hseparated hstrip
    (by
      change spec.convexCCW = true
      exact hconvex)
  change CoversSpace
      (fundamentalCellCopies spec.latticeV.toPlane spec.latticeU.toPlane
        (fun tile : Fin spec.cellTiles.size =>
          convexHull ℝ (spec.tileVertexSet tile.val))) ∧
    InteriorsPairwiseDisjointIn
      (fundamentalCellCopies spec.latticeV.toPlane spec.latticeU.toPlane
        (fun tile : Fin spec.cellTiles.size =>
          convexHull ℝ (spec.tileVertexSet tile.val))) at hswapped
  exact fundamentalCellCopies_swap_tiles_plane spec.latticeU.toPlane
    spec.latticeV.toPlane
    (fun tile : Fin spec.cellTiles.size =>
      convexHull ℝ (spec.tileVertexSet tile.val)) hswapped

end PeriodicSpec

end TessellaExact
