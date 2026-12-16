module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.List.Flatten
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified Complex plane geometry core

Provides the single mathematical plane model over {lean}`ℂ` shared by Penrose P2, P3,
P1, and periodic-lattice proofs:
* {lit}`lineMap` with affine/similarity invariance ({lit}`lineMap_mul`, {lit}`lineMap_add`)
* a single {lit}`signedArea` function (unifying {lit}`twiceSignedArea` and {lit}`triangleDeterminant`)
* squared distances via {lit}`Complex.normSq (a - b)`
* barycentric triangles, interiors, bounding boxes, and pruning
* a generic {lit}`SubdivisionRule` bundling step invariants so P2/P3/AB share all
  finite-level coverage, disjointness, multiplicity, and pruning theorems
-/

public section

namespace Tessella.Proofs

open Complex

/-- Linear interpolation on a complex segment. -/
@[expose] def lineMap (a b : ℂ) (t : ℝ) : ℂ :=
  (1 - (t : ℂ)) * a + (t : ℂ) * b

@[simp] theorem lineMap_re (a b : ℂ) (t : ℝ) :
    (lineMap a b t).re = (1 - t) * a.re + t * b.re := by
  simp [lineMap]

@[simp] theorem lineMap_im (a b : ℂ) (t : ℝ) :
    (lineMap a b t).im = (1 - t) * a.im + t * b.im := by
  simp [lineMap]

@[simp] theorem lineMap_zero (a b : ℂ) : lineMap a b 0 = a := by
  simp [lineMap]

@[simp] theorem lineMap_one (a b : ℂ) : lineMap a b 1 = b := by
  simp [lineMap]

@[simp] theorem lineMap_self (a : ℂ) (t : ℝ) : lineMap a a t = a := by
  simp [lineMap]; ring

theorem lineMap_mul (s a b : ℂ) (t : ℝ) :
    s * lineMap a b t = lineMap (s * a) (s * b) t := by
  simp [lineMap]; ring

theorem lineMap_add (v a b : ℂ) (t : ℝ) :
    v + lineMap a b t = lineMap (v + a) (v + b) t := by
  simp [lineMap]; ring

theorem lineMap_comp (a b : ℂ) (s₁ s₂ t : ℝ) :
    lineMap (lineMap a b s₁) (lineMap a b s₂) t =
      lineMap a b ((1 - t) * s₁ + t * s₂) := by
  simp [lineMap]; ring

/-- Twice the signed area of the triangle {lean}`(a, b, c)` in {lean}`ℂ`. -/
@[expose] def signedArea (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

theorem signedArea_eq_im (a b c : ℂ) :
    signedArea a b c = ((c - a) * starRingEnd ℂ (b - a)).im := by
  simp [signedArea, Complex.mul_im]
  ring

theorem signedArea_swap (a b c : ℂ) :
    signedArea a c b = -signedArea a b c := by
  simp [signedArea]; ring

theorem signedArea_cycle (a b c : ℂ) :
    signedArea b c a = signedArea a b c := by
  simp [signedArea]; ring

@[simp] theorem signedArea_mul (s a b c : ℂ) :
    signedArea (s * a) (s * b) (s * c) = Complex.normSq s * signedArea a b c := by
  simp [signedArea, Complex.normSq_apply]; ring

@[simp] theorem signedArea_add (v a b c : ℂ) :
    signedArea (v + a) (v + b) (v + c) = signedArea a b c := by
  simp [signedArea]

theorem signedArea_lineMap_left (a d b c : ℂ) (t : ℝ) :
    signedArea (lineMap a d t) b c =
      (1 - t) * signedArea a b c + t * signedArea d b c := by
  simp [signedArea, lineMap]; ring

theorem signedArea_lineMap_right (p a b : ℂ) (t : ℝ) :
    signedArea p (lineMap a b t) b = (1 - t) * signedArea p a b := by
  simp [signedArea, lineMap]; ring

theorem signedArea_self_left (a b : ℂ) : signedArea a a b = 0 := by
  simp [signedArea]

theorem signedArea_self_right (a b : ℂ) : signedArea a b b = 0 := by
  simp [signedArea]; ring

theorem signedArea_self_outer (a b : ℂ) : signedArea a b a = 0 := by
  simp [signedArea]

theorem normSq_sub_comm (a b : ℂ) :
    Complex.normSq (a - b) = Complex.normSq (b - a) := by
  rw [← Complex.normSq_neg, neg_sub]

/-- Squared Euclidean distance between two points in {lean}`ℂ`. -/
@[expose] def squaredDistance (a b : ℂ) : ℝ := Complex.normSq (a - b)

theorem squaredDistance_eq (a b : ℂ) :
    squaredDistance a b = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
  simp [squaredDistance, Complex.normSq_apply]; ring

theorem squaredDistance_comm (a b : ℂ) : squaredDistance a b = squaredDistance b a :=
  normSq_sub_comm a b

@[simp] theorem squaredDistance_self (a : ℂ) : squaredDistance a a = 0 := by
  simp [squaredDistance]

theorem ne_of_squaredDistance_ne_zero {a b : ℂ} (h : squaredDistance a b ≠ 0) : a ≠ b := by
  intro he
  subst he
  exact h (squaredDistance_self a)

theorem normSq_lineMap_sub (a b c : ℂ) (t : ℝ) :
    Complex.normSq (lineMap a b t - c) =
      (1 - t) * Complex.normSq (a - c) + t * Complex.normSq (b - c) -
        t * (1 - t) * Complex.normSq (a - b) := by
  simp [Complex.normSq_apply, lineMap]; ring

theorem normSq_lineMap_le {a b : ℂ} {r t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (ha : Complex.normSq a ≤ r) (hb : Complex.normSq b ≤ r) :
    Complex.normSq (lineMap a b t) ≤ r := by
  have h := normSq_lineMap_sub a b 0 t
  simp only [sub_zero] at h
  rw [h]
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - t by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hb ht₀
  have h₃ : 0 ≤ t * (1 - t) * Complex.normSq (a - b) :=
    mul_nonneg (mul_nonneg ht₀ (by linarith)) (Complex.normSq_nonneg _)
  nlinarith

theorem normSq_lineMap_lt {a b : ℂ} {r t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (ha : Complex.normSq a ≤ r) (hb : Complex.normSq b ≤ r) (hne : a ≠ b) :
    Complex.normSq (lineMap a b t) < r := by
  have h := normSq_lineMap_sub a b 0 t
  simp only [sub_zero] at h
  rw [h]
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 - t by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hb (le_of_lt ht₀)
  have hpos : 0 < Complex.normSq (a - b) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have h₃ : 0 < t * (1 - t) * Complex.normSq (a - b) :=
    mul_pos (mul_pos ht₀ (by linarith)) hpos
  nlinarith

/-- Closed triangle as the convex hull of {lean}`(a, b, c)` in {lean}`ℂ`. -/
@[expose] def InTriangle (p a b c : ℂ) : Prop :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    p = (u : ℂ) * a + (v : ℂ) * b + (w : ℂ) * c

/-- Image of the open standard 2-simplex under {lean}`(a, b, c)` (agrees with the
topological interior when {lean}`signedArea a b c ≠ 0`). -/
@[expose] def InTriangleInterior (p a b c : ℂ) : Prop :=
  ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
    p = (u : ℂ) * a + (v : ℂ) * b + (w : ℂ) * c

theorem triangle_swap {p a b c : ℂ} (h : InTriangle p a b c) :
    InTriangle p a c b := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hp⟩
  exact ⟨u, w, v, hu, hw, hv, by linarith, by rw [hp]; ring⟩

theorem triangle_rotate {p a b c : ℂ} (h : InTriangle p a b c) :
    InTriangle p b c a := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hp⟩
  exact ⟨v, w, u, hv, hw, hu, by linarith, by rw [hp]; ring⟩

theorem interior_swap {p a b c : ℂ} (h : InTriangleInterior p a b c) :
    InTriangleInterior p a c b := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hp⟩
  exact ⟨u, w, v, hu, hw, hv, by linarith, by rw [hp]; ring⟩

theorem interior_rotate {p a b c : ℂ} (h : InTriangleInterior p a b c) :
    InTriangleInterior p b c a := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hp⟩
  exact ⟨v, w, u, hv, hw, hu, by linarith, by rw [hp]; ring⟩

theorem interior_centroid (a b c : ℂ) :
    InTriangleInterior (((1 / 3 : ℝ) : ℂ) * a + ((1 / 3 : ℝ) : ℂ) * b +
      ((1 / 3 : ℝ) : ℂ) * c) a b c :=
  ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

theorem barycentric_unique {a b c : ℂ} {u v w u' v' w' : ℝ}
    (hdet : signedArea a b c ≠ 0)
    (hs : u + v + w = 1) (hs' : u' + v' + w' = 1)
    (h : (u : ℂ) * a + (v : ℂ) * b + (w : ℂ) * c =
      (u' : ℂ) * a + (v' : ℂ) * b + (w' : ℂ) * c) :
    u = u' ∧ v = v' ∧ w = w' := by
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero] at hx hy
  have hx' : (u - u') * (a.re - c.re) + (v - v') * (b.re - c.re) = 0 := by
    have hsum : u + v + w = u' + v' + w' := by linarith
    have := congrArg (· * c.re) hsum
    nlinarith
  have hy' : (u - u') * (a.im - c.im) + (v - v') * (b.im - c.im) = 0 := by
    have hsum : u + v + w = u' + v' + w' := by linarith
    have := congrArg (· * c.im) hsum
    nlinarith
  have hdet' : (a.re - c.re) * (b.im - c.im) - (a.im - c.im) * (b.re - c.re) ≠ 0 := by
    intro hd; apply hdet; simp [signedArea]; nlinarith
  have hu : (u - u') * ((a.re - c.re) * (b.im - c.im) - (a.im - c.im) * (b.re - c.re)) = 0 := by
    calc
      _ = ((u - u') * (a.re - c.re) + (v - v') * (b.re - c.re)) * (b.im - c.im) -
          ((u - u') * (a.im - c.im) + (v - v') * (b.im - c.im)) * (b.re - c.re) := by ring
      _ = 0 := by rw [hx', hy']; ring
  have hv : (v - v') * ((a.re - c.re) * (b.im - c.im) - (a.im - c.im) * (b.re - c.re)) = 0 := by
    calc
      _ = ((u - u') * (a.im - c.im) + (v - v') * (b.im - c.im)) * (a.re - c.re) -
          ((u - u') * (a.re - c.re) + (v - v') * (b.re - c.re)) * (a.im - c.im) := by ring
      _ = 0 := by rw [hx', hy']; ring
  have h_u : u = u' := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hdet')
  have h_v : v = v' := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right hdet')
  exact ⟨h_u, h_v, by linarith⟩

theorem edge_split_covers (a b c p : ℂ) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p a b c) :
    InTriangle p c (lineMap a b t) b ∨ InTriangle p (lineMap a b t) c a := by
  rcases hp with ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
  have hpos : 0 < 1 - t := by linarith
  by_cases h : t * u ≤ (1 - t) * v
  · left
    have hq : t * u / (1 - t) ≤ v := (div_le_iff₀ hpos).2 (by nlinarith)
    refine ⟨w, u / (1 - t), v - t * u / (1 - t), hw,
      div_nonneg hu (le_of_lt hpos), by linarith, ?_, ?_⟩
    · have : u / (1 - t) * (1 - t) = u := div_mul_cancel₀ u (ne_of_gt hpos)
      have : t * u / (1 - t) = u / (1 - t) * t := by ring
      nlinarith
    · simp only [lineMap]
      push_cast
      have hne : (1 - (t : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt hpos
      field_simp [hne]
      ring
  · right
    have hq : (1 - t) * v / t ≤ u := (div_le_iff₀ ht₀).2 (by nlinarith)
    refine ⟨v / t, w, u - (1 - t) * v / t,
      div_nonneg hv (le_of_lt ht₀), hw, by linarith, ?_, ?_⟩
    · have : v / t * t = v := div_mul_cancel₀ v (ne_of_gt ht₀)
      have : (1 - t) * v / t = v / t * (1 - t) := by ring
      nlinarith
    · simp only [lineMap]
      push_cast
      have hne : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht₀
      field_simp [hne]
      ring

theorem edge_split_left_interior {a b c p : ℂ} {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (h : InTriangleInterior p c (lineMap a b t) b) :
    InTriangleInterior p a b c := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
  refine ⟨v * (1 - t), v * t + w, u, mul_pos hv (by linarith),
    add_pos (mul_pos hv ht₀) hw, hu, by nlinarith, ?_⟩
  simp only [lineMap]; push_cast; ring

theorem edge_split_right_interior {a b c p : ℂ} {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (h : InTriangleInterior p (lineMap a b t) c a) :
    InTriangleInterior p a b c := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
  refine ⟨u * (1 - t) + w, u * t, v, add_pos (mul_pos hu (by linarith)) hw,
    mul_pos hu ht₀, hv, by nlinarith, ?_⟩
  simp only [lineMap]; push_cast; ring

theorem edge_split_interiors_disjoint {a b c p : ℂ} {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (hdet : signedArea a b c ≠ 0)
    (h₁ : InTriangleInterior p c (lineMap a b t) b)
    (h₂ : InTriangleInterior p (lineMap a b t) c a) : False := by
  rcases h₁ with ⟨u, v, w, hu, hv, hw, hsum, hp₁⟩
  rcases h₂ with ⟨u', v', w', hu', hv', hw', hsum', hp₂⟩
  have heq : ((v * (1 - t) : ℝ) : ℂ) * a + ((v * t + w : ℝ) : ℂ) * b + (u : ℂ) * c =
      ((u' * (1 - t) + w' : ℝ) : ℂ) * a + ((u' * t : ℝ) : ℂ) * b + (v' : ℂ) * c := by
    have h1 : p = ((v * (1 - t) : ℝ) : ℂ) * a + ((v * t + w : ℝ) : ℂ) * b + (u : ℂ) * c := by
      rw [hp₁]; simp only [lineMap]; push_cast; ring
    have h2 : p = ((u' * (1 - t) + w' : ℝ) : ℂ) * a + ((u' * t : ℝ) : ℂ) * b + (v' : ℂ) * c := by
      rw [hp₂]; simp only [lineMap]; push_cast; ring
    exact h1.symm.trans h2
  obtain ⟨ha, hb, _⟩ := barycentric_unique hdet (by nlinarith) (by nlinarith) heq
  have htw : 0 < t * w' := mul_pos ht₀ hw'
  have hsw : 0 < (1 - t) * w := mul_pos (by linarith) hw
  nlinarith

/-- Axis-aligned box in {lean}`ℂ`. -/
@[ext] structure Box where
  minX : ℝ
  minY : ℝ
  maxX : ℝ
  maxY : ℝ

@[expose] def InBox (z : ℂ) (box : Box) : Prop :=
  box.minX ≤ z.re ∧ z.re ≤ box.maxX ∧ box.minY ≤ z.im ∧ z.im ≤ box.maxY

@[expose] def ValidBox (box : Box) : Prop :=
  box.minX ≤ box.maxX ∧ box.minY ≤ box.maxY

@[expose] def BoxesDisjoint (a b : Box) : Prop :=
  a.maxX < b.minX ∨ b.maxX < a.minX ∨ a.maxY < b.minY ∨ b.maxY < a.minY

@[expose] def ExpandBox (box : Box) (margin : ℝ) : Box :=
  ⟨box.minX - margin, box.minY - margin, box.maxX + margin, box.maxY + margin⟩

@[expose] def boundingBox (a b c : ℂ) : Box :=
  ⟨min a.re (min b.re c.re), min a.im (min b.im c.im),
    max a.re (max b.re c.re), max a.im (max b.im c.im)⟩

theorem triangle_in_box {p a b c : ℂ} {box : Box}
    (ha : InBox a box) (hb : InBox b box) (hc : InBox c box)
    (hp : InTriangle p a b c) : InBox p box := by
  rcases ha with ⟨hax₀, hax₁, hay₀, hay₁⟩
  rcases hb with ⟨hbx₀, hbx₁, hby₀, hby₁⟩
  rcases hc with ⟨hcx₀, hcx₁, hcy₀, hcy₁⟩
  rcases hp with ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
  simp only [InBox, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
  have hx₀ := congrArg (· * box.minX) hsum
  have hx₁ := congrArg (· * box.maxX) hsum
  have hy₀ := congrArg (· * box.minY) hsum
  have hy₁ := congrArg (· * box.maxY) hsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hax₀),
      mul_nonneg hv (sub_nonneg.mpr hbx₀), mul_nonneg hw (sub_nonneg.mpr hcx₀)]
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hax₁),
      mul_nonneg hv (sub_nonneg.mpr hbx₁), mul_nonneg hw (sub_nonneg.mpr hcx₁)]
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hay₀),
      mul_nonneg hv (sub_nonneg.mpr hby₀), mul_nonneg hw (sub_nonneg.mpr hcy₀)]
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hay₁),
      mul_nonneg hv (sub_nonneg.mpr hby₁), mul_nonneg hw (sub_nonneg.mpr hcy₁)]

theorem lineMap_in_box {a b : ℂ} {box : Box} {t : ℝ}
    (ha : InBox a box) (hb : InBox b box) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    InBox (lineMap a b t) box := by
  apply triangle_in_box ha hb hb
  refine ⟨1 - t, t, 0, by linarith, ht₀, le_refl _, by ring, ?_⟩
  simp [lineMap]

theorem disjoint_boxes_no_common_point {a b : Box} (h : BoxesDisjoint a b) :
    ∀ p, InBox p a → ¬ InBox p b := by
  intro p ha hb
  rcases ha with ⟨ha₀, ha₁, ha₂, ha₃⟩
  rcases hb with ⟨hb₀, hb₁, hb₂, hb₃⟩
  rcases h with h | h | h | h <;> linarith

theorem nondisjoint_boxes_have_common_point {a b : Box} (ha : ValidBox a) (hb : ValidBox b)
    (h : ¬ BoxesDisjoint a b) : ∃ p, InBox p a ∧ InBox p b := by
  have h' : b.minX ≤ a.maxX ∧ a.minX ≤ b.maxX ∧ b.minY ≤ a.maxY ∧ a.minY ≤ b.maxY := by
    simpa [BoxesDisjoint, not_or, not_lt] using h
  rcases ha with ⟨hax, hay⟩
  rcases hb with ⟨hbx, hby⟩
  rcases h' with ⟨hx₀, hx₁, hy₀, hy₁⟩
  refine ⟨⟨max a.minX b.minX, max a.minY b.minY⟩, ?_, ?_⟩
  · exact ⟨le_max_left _ _, max_le hax hx₀, le_max_left _ _, max_le hay hy₀⟩
  · exact ⟨le_max_right _ _, max_le hx₁ hbx, le_max_right _ _, max_le hy₁ hby⟩

/-- If a visible half lies within {name}`margin` of a shared vertex, that vertex—and
therefore its partner half—meets the expanded target. -/
theorem shared_vertex_in_halo {a b c p : ℂ} {target : Box} {margin : ℝ}
    (hm : 0 ≤ margin)
    (ha : InBox a ⟨b.re - margin, b.im - margin, b.re + margin, b.im + margin⟩)
    (hc : InBox c ⟨b.re - margin, b.im - margin, b.re + margin, b.im + margin⟩)
    (hp : InTriangle p a b c) (hvisible : InBox p target) :
    InBox b (ExpandBox target margin) := by
  have hb : InBox b ⟨b.re - margin, b.im - margin, b.re + margin, b.im + margin⟩ := by
    simpa [InBox] using hm
  have hnear := triangle_in_box ha hb hc hp
  simp [InBox] at hnear hvisible
  simp [InBox, ExpandBox]
  rcases hnear with ⟨hn₀, hn₁, hn₂, hn₃⟩
  rcases hvisible with ⟨hv₀, hv₁, hv₂, hv₃⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Generic finite-level subdivision rule over a triangle carrier {name}`α` embedded in {lean}`ℂ`. -/
structure SubdivisionRule (α : Type) where
  step : α → List α
  a : α → ℂ
  b : α → ℂ
  c : α → ℂ

namespace SubdivisionRule

variable {α : Type} (R : SubdivisionRule α)

@[expose] def Nondegenerate (tri : α) : Prop :=
  signedArea (R.a tri) (R.b tri) (R.c tri) ≠ 0

@[expose] def levels (roots : List α) : ℕ → List α
  | 0 => roots
  | n + 1 => (levels roots n).flatMap R.step

inductive DescendantAt : ℕ → α → α → Prop where
  | zero (root : α) : DescendantAt 0 root root
  | next {n : ℕ} {root parent child : α} :
      DescendantAt n root parent → child ∈ R.step parent → DescendantAt (n + 1) root child

theorem mem_levels (roots : List α) (n : ℕ) (x : α) :
    x ∈ R.levels roots n ↔ ∃ root ∈ roots, R.DescendantAt n root x := by
  induction n generalizing x with
  | zero =>
      simp only [levels]
      exact ⟨fun hx => ⟨x, hx, .zero x⟩, fun ⟨_, hr, h⟩ => by cases h; exact hr⟩
  | succ n ih =>
      simp only [levels, List.mem_flatMap]
      constructor
      · rintro ⟨parent, hparent, hx⟩
        obtain ⟨root, hr, hd⟩ := (ih parent).mp hparent
        exact ⟨root, hr, .next hd hx⟩
      · rintro ⟨root, hr, hd⟩
        cases hd with
        | next hparent hx => exact ⟨_, (ih _).mpr ⟨root, hr, hparent⟩, hx⟩

theorem levels_nodup (roots : List α)
    (hroot : roots.Nodup)
    (hchildren : ∀ n parent, parent ∈ R.levels roots n → (R.step parent).Nodup)
    (hdisjoint : ∀ n left right, left ∈ R.levels roots n →
      right ∈ R.levels roots n → left ≠ right → ∀ p,
      InTriangleInterior p (R.a left) (R.b left) (R.c left) →
        InTriangleInterior p (R.a right) (R.b right) (R.c right) → False)
    (hstep : ∀ parent child p, child ∈ R.step parent →
      InTriangleInterior p (R.a child) (R.b child) (R.c child) →
      InTriangleInterior p (R.a parent) (R.b parent) (R.c parent)) :
    ∀ n, (R.levels roots n).Nodup := by
  intro n
  induction n with
  | zero => exact hroot
  | succ n ih =>
      simp only [levels, List.nodup_flatMap]
      refine ⟨hchildren n, ?_⟩
      apply ih.imp_of_mem
      intro left right hl hr hne
      apply List.disjoint_left.mpr
      intro child hcl hcr
      exact hdisjoint n left right hl hr hne _
        (hstep left child _ hcl (interior_centroid _ _ _))
        (hstep right child _ hcr (interior_centroid _ _ _))

end SubdivisionRule

end Tessella.Proofs
