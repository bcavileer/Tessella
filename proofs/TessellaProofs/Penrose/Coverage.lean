module

public import TessellaProofs.Penrose.Pruning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace TessellaProofs

/-- Splitting an edge of a triangle covers the parent for an interior split point. -/
theorem edge_split_covers (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p a b c) :
    InTriangle p c (lerp a b t) b ∨ InTriangle p (lerp a b t) c a := by
  rcases hp with ⟨u, v, w, hu, hv, hw, hsum, hpx, hpy⟩
  have hpos : 0 < 1 - t := by linarith
  by_cases h : t * u ≤ (1 - t) * v
  · left
    have hq : t * u / (1 - t) ≤ v := (div_le_iff₀ hpos).2 (by nlinarith)
    have huq : u / (1 - t) * (1 - t) = u := div_mul_cancel₀ u (ne_of_gt hpos)
    have htq : u / (1 - t) * t = t * u / (1 - t) := by ring
    refine ⟨w, u / (1 - t), v - t * u / (1 - t), hw,
      div_nonneg hu (le_of_lt hpos), by linarith, ?_, ?_, ?_⟩
    · nlinarith
    · rw [hpx]
      simp [lerp]
      field_simp; ring
    · rw [hpy]
      simp [lerp]
      field_simp; ring
  · right
    have hq : (1 - t) * v / t ≤ u := (div_le_iff₀ ht₀).2 (by nlinarith)
    have hvq : v / t * t = v := div_mul_cancel₀ v (ne_of_gt ht₀)
    have htq : v / t * (1 - t) = (1 - t) * v / t := by ring
    refine ⟨v / t, w, u - (1 - t) * v / t,
      div_nonneg hv (le_of_lt ht₀), hw, by linarith, ?_, ?_, ?_⟩
    · nlinarith
    · rw [hpx]
      simp [lerp]
      field_simp; ring
    · rw [hpy]
      simp [lerp]
      field_simp; ring

theorem triangle_rotate {p a b c : Point} (h : InTriangle p a b c) :
    InTriangle p b c a := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hpx, hpy⟩
  refine ⟨v, w, u, hv, hw, hu, by linarith, ?_, ?_⟩ <;> nlinarith

theorem triangle_swap {p a b c : Point} (h : InTriangle p a b c) :
    InTriangle p a c b := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hpx, hpy⟩
  refine ⟨u, w, v, hu, hw, hv, by linarith, ?_, ?_⟩ <;> nlinarith

/-- A nondegenerate triangle has unique affine barycentric coordinates. -/
theorem barycentric_unique (a b c : Point) (u v w u' v' w' : ℝ)
    (hdet : (a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x) ≠ 0)
    (hs : u + v + w = 1) (hs' : u' + v' + w' = 1)
    (hx : u * a.x + v * b.x + w * c.x = u' * a.x + v' * b.x + w' * c.x)
    (hy : u * a.y + v * b.y + w * c.y = u' * a.y + v' * b.y + w' * c.y) :
    u = u' ∧ v = v' ∧ w = w' := by
  have hsum : u + v + w = u' + v' + w' := by linarith
  have hxsum := congrArg (fun z : ℝ => z * c.x) hsum
  have hysum := congrArg (fun z : ℝ => z * c.y) hsum
  have hx' : (u - u') * (a.x - c.x) + (v - v') * (b.x - c.x) = 0 := by nlinarith
  have hy' : (u - u') * (a.y - c.y) + (v - v') * (b.y - c.y) = 0 := by nlinarith
  have hu : (u - u') *
      ((a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x)) = 0 := by
    calc
      _ = ((u - u') * (a.x - c.x) + (v - v') * (b.x - c.x)) * (b.y - c.y) -
          ((u - u') * (a.y - c.y) + (v - v') * (b.y - c.y)) * (b.x - c.x) := by ring
      _ = 0 := by rw [hx', hy']; ring
  have hv : (v - v') *
      ((a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x)) = 0 := by
    calc
      _ = ((u - u') * (a.y - c.y) + (v - v') * (b.y - c.y)) * (a.x - c.x) -
          ((u - u') * (a.x - c.x) + (v - v') * (b.x - c.x)) * (a.y - c.y) := by ring
      _ = 0 := by rw [hx', hy']; ring
  have h_u : u = u' := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hdet)
  have h_v : v = v' := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right hdet)
  exact ⟨h_u, h_v, by linarith⟩

@[expose] def InTriangleInterior (p a b c : Point) : Prop :=
  ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
    p.x = u * a.x + v * b.x + w * c.x ∧
    p.y = u * a.y + v * b.y + w * c.y

theorem interior_swap {p a b c : Point} (h : InTriangleInterior p a b c) :
    InTriangleInterior p a c b := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hpx, hpy⟩
  refine ⟨u, w, v, hu, hw, hv, by linarith, ?_, ?_⟩ <;> nlinarith

theorem interior_rotate {p a b c : Point} (h : InTriangleInterior p a b c) :
    InTriangleInterior p b c a := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hpx, hpy⟩
  refine ⟨v, w, u, hv, hw, hu, by linarith, ?_, ?_⟩ <;> nlinarith

theorem edge_split_left_interior {a b c p : Point} {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (h : InTriangleInterior p c (lerp a b t) b) :
    InTriangleInterior p a b c := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hx, hy⟩
  refine ⟨v * (1 - t), v * t + w, u, mul_pos hv (by linarith),
    add_pos (mul_pos hv ht₀) hw, hu, ?_, ?_, ?_⟩
  · nlinarith
  · simp [lerp] at hx
    nlinarith
  · simp [lerp] at hy
    nlinarith

theorem edge_split_right_interior {a b c p : Point} {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (h : InTriangleInterior p (lerp a b t) c a) :
    InTriangleInterior p a b c := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hx, hy⟩
  refine ⟨u * (1 - t) + w, u * t, v, add_pos (mul_pos hu (by linarith)) hw,
    mul_pos hu ht₀, hv, ?_, ?_, ?_⟩
  · nlinarith
  · simp [lerp] at hx
    nlinarith
  · simp [lerp] at hy
    nlinarith

theorem interior_second_split_left {a b c p : Point} {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (h : InTriangleInterior p (lerp b a t) c b) :
    InTriangleInterior p c a b := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hx, hy⟩
  refine ⟨v, u * t, u * (1 - t) + w, hv, mul_pos hu ht₀,
    add_pos (mul_pos hu (by linarith)) hw, ?_, ?_, ?_⟩
  · nlinarith
  · simp [lerp] at hx
    nlinarith
  · simp [lerp] at hy
    nlinarith

theorem interior_second_split_right {a b c p : Point} {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (h : InTriangleInterior p c (lerp b a t) a) :
    InTriangleInterior p c a b := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hx, hy⟩
  refine ⟨u, v * t + w, v * (1 - t), hu,
    add_pos (mul_pos hv ht₀) hw, mul_pos hv (by linarith), ?_, ?_, ?_⟩
  · nlinarith
  · simp [lerp] at hx
    nlinarith
  · simp [lerp] at hy
    nlinarith

theorem edge_split_interiors_disjoint (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hdet : (a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x) ≠ 0)
    (h₁ : InTriangleInterior p c (lerp a b t) b)
    (h₂ : InTriangleInterior p (lerp a b t) c a) : False := by
  rcases h₁ with ⟨u, v, w, hu, hv, hw, hsum, hx, hy⟩
  rcases h₂ with ⟨u', v', w', hu', hv', hw', hsum', hx', hy'⟩
  simp [lerp] at hx hy hx' hy'
  have hs₁ : v * (1 - t) + (v * t + w) + u = 1 := by nlinarith
  have hs₂ : (u' * (1 - t) + w') + u' * t + v' = 1 := by nlinarith
  have hpx : v * (1 - t) * a.x + (v * t + w) * b.x + u * c.x =
      (u' * (1 - t) + w') * a.x + u' * t * b.x + v' * c.x := by nlinarith
  have hpy : v * (1 - t) * a.y + (v * t + w) * b.y + u * c.y =
      (u' * (1 - t) + w') * a.y + u' * t * b.y + v' * c.y := by nlinarith
  obtain ⟨ha, hb, _⟩ := barycentric_unique a b c
    (v * (1 - t)) (v * t + w) u (u' * (1 - t) + w') (u' * t) v'
    hdet hs₁ hs₂ hpx hpy
  have ha' := congrArg (fun z : ℝ => z * t) ha
  have hb' := congrArg (fun z : ℝ => z * (1 - t)) hb
  have htw : 0 < t * w' := mul_pos ht₀ hw'
  have hsw : 0 < (1 - t) * w := mul_pos (by linarith) hw
  nlinarith

theorem p3_acute_interiors_disjoint (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hdet : (a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x) ≠ 0)
    (h₁ : InTriangleInterior p c (lerp a b t) b)
    (h₂ : InTriangleInterior p (lerp a b t) c a) : False :=
  edge_split_interiors_disjoint a b c p t ht₀ ht₁ hdet h₁ h₂

theorem p2_dart_interiors_disjoint (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hdet : (a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x) ≠ 0)
    (h₁ : InTriangleInterior p b (lerp c a t) a)
    (h₂ : InTriangleInterior p (lerp c a t) c b) : False := by
  have hdet' : (c.x - b.x) * (a.y - b.y) - (c.y - b.y) * (a.x - b.x) ≠ 0 := by
    intro h
    apply hdet
    nlinarith
  exact edge_split_interiors_disjoint c a b p t ht₀ ht₁ hdet' h₁ (interior_swap h₂)

theorem p3_gnomon_first_second_disjoint (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hdet : (a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x) ≠ 0)
    (h₁ : InTriangleInterior p (lerp b c t) c a)
    (h₂ : InTriangleInterior p (lerp b a t) (lerp b c t) b) : False := by
  have hdet' : (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x) ≠ 0 := by
    intro h
    apply hdet
    nlinarith
  exact edge_split_interiors_disjoint b c a p t ht₀ ht₁ hdet'
    (interior_rotate (interior_rotate h₁)) (interior_second_split_left ht₀ ht₁ h₂)

theorem p3_gnomon_first_third_disjoint (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hdet : (a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x) ≠ 0)
    (h₁ : InTriangleInterior p (lerp b c t) c a)
    (h₃ : InTriangleInterior p (lerp b c t) (lerp b a t) a) : False := by
  have hdet' : (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x) ≠ 0 := by
    intro h
    apply hdet
    nlinarith
  exact edge_split_interiors_disjoint b c a p t ht₀ ht₁ hdet'
    (interior_rotate (interior_rotate h₁)) (interior_second_split_right ht₀ ht₁ h₃)

theorem p3_gnomon_second_third_disjoint (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hdet : (a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x) ≠ 0)
    (h₂ : InTriangleInterior p (lerp b a t) (lerp b c t) b)
    (h₃ : InTriangleInterior p (lerp b c t) (lerp b a t) a) : False := by
  have hdet' : (b.x - (lerp b c t).x) * (a.y - (lerp b c t).y) -
      (b.y - (lerp b c t).y) * (a.x - (lerp b c t).x) ≠ 0 := by
    intro h
    have hmul : t * ((a.x - c.x) * (b.y - c.y) -
        (a.y - c.y) * (b.x - c.x)) = 0 := by
      simp [lerp] at h
      nlinarith
    exact hdet ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht₀))
  exact edge_split_interiors_disjoint b a (lerp b c t) p t ht₀ ht₁ hdet' h₃ h₂

theorem p2_kite_first_third_disjoint (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hdet : (a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x) ≠ 0)
    (h₁ : InTriangleInterior p (lerp b c t) (lerp a b t) b)
    (h₃ : InTriangleInterior p c a (lerp b c t)) : False := by
  have hdet' : (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x) ≠ 0 := by
    intro h
    apply hdet
    nlinarith
  exact edge_split_interiors_disjoint b c a p t ht₀ ht₁ hdet'
    (interior_rotate h₃) (interior_swap (interior_second_split_right ht₀ ht₁ h₁))

theorem p2_kite_second_third_disjoint (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hdet : (a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x) ≠ 0)
    (h₂ : InTriangleInterior p (lerp a b t) a (lerp b c t))
    (h₃ : InTriangleInterior p c a (lerp b c t)) : False := by
  have hdet' : (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x) ≠ 0 := by
    intro h
    apply hdet
    nlinarith
  exact edge_split_interiors_disjoint b c a p t ht₀ ht₁ hdet'
    (interior_rotate h₃) (interior_swap (interior_second_split_left ht₀ ht₁ (interior_swap h₂)))

theorem p2_kite_first_second_disjoint (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hdet : (a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x) ≠ 0)
    (h₁ : InTriangleInterior p (lerp b c t) (lerp a b t) b)
    (h₂ : InTriangleInterior p (lerp a b t) a (lerp b c t)) : False := by
  have hdet' : (a.x - (lerp b c t).x) * (b.y - (lerp b c t).y) -
      (a.y - (lerp b c t).y) * (b.x - (lerp b c t).x) ≠ 0 := by
    intro h
    have hmul : t * ((a.x - c.x) * (b.y - c.y) -
        (a.y - c.y) * (b.x - c.x)) = 0 := by
      simp [lerp] at h
      nlinarith
    exact hdet ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht₀))
  exact edge_split_interiors_disjoint a b (lerp b c t) p t ht₀ ht₁ hdet' h₁ (interior_swap h₂)

theorem p3_acute_covers (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p a b c) :
    InTriangle p c (lerp a b t) b ∨ InTriangle p (lerp a b t) c a :=
  edge_split_covers a b c p t ht₀ ht₁ hp

theorem p3_gnomon_covers (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p a b c) :
    InTriangle p (lerp b c t) c a ∨
      InTriangle p (lerp b a t) (lerp b c t) b ∨
      InTriangle p (lerp b c t) (lerp b a t) a := by
  rcases edge_split_covers b c a p t ht₀ ht₁ (triangle_rotate hp) with h | h
  · exact Or.inl (triangle_rotate h)
  · have parent : InTriangle p b a (lerp b c t) := triangle_swap (triangle_rotate (triangle_rotate h))
    rcases edge_split_covers b a (lerp b c t) p t ht₀ ht₁ parent with h₁ | h₂
    · exact Or.inr (Or.inr h₁)
    · exact Or.inr (Or.inl h₂)

theorem p2_kite_covers (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p a b c) :
    InTriangle p (lerp b c t) (lerp a b t) b ∨
      InTriangle p (lerp a b t) a (lerp b c t) ∨
      InTriangle p c a (lerp b c t) := by
  rcases edge_split_covers b c a p t ht₀ ht₁ (triangle_rotate hp) with h | h
  · exact Or.inr (Or.inr (triangle_rotate (triangle_rotate h)))
  · have parent : InTriangle p a b (lerp b c t) := triangle_rotate h
    rcases edge_split_covers a b (lerp b c t) p t ht₀ ht₁ parent with h₁ | h₂
    · exact Or.inl h₁
    · exact Or.inr (Or.inl (triangle_swap h₂))

theorem p2_dart_covers (a b c p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p a b c) :
    InTriangle p b (lerp c a t) a ∨ InTriangle p (lerp c a t) c b := by
  rcases edge_split_covers c a b p t ht₀ ht₁ (triangle_rotate (triangle_rotate hp)) with h | h
  · exact Or.inl h
  · exact Or.inr (triangle_swap h)

theorem p2_step_covers (tri : Triangle) (p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p tri.a tri.b tri.c) :
    ∃ child ∈ p2Children tri t, InTriangle p child.a child.b child.c := by
  cases tri with
  | mk kind a b c =>
    cases kind with
    | false =>
      rcases p2_kite_covers a b c p t ht₀ ht₁ hp with h | h | h
      · exact ⟨⟨true, lerp b c t, lerp a b t, b⟩, by simp [p2Children], h⟩
      · exact ⟨⟨false, lerp a b t, a, lerp b c t⟩, by simp [p2Children], h⟩
      · exact ⟨⟨false, c, a, lerp b c t⟩, by simp [p2Children], h⟩
    | true =>
      rcases p2_dart_covers a b c p t ht₀ ht₁ hp with h | h
      · exact ⟨⟨true, b, lerp c a t, a⟩, by simp [p2Children], h⟩
      · exact ⟨⟨false, lerp c a t, c, b⟩, by simp [p2Children], h⟩

theorem p3_step_covers (tri : Triangle) (p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p tri.a tri.b tri.c) :
    ∃ child ∈ p3Children tri t, InTriangle p child.a child.b child.c := by
  cases tri with
  | mk kind a b c =>
    cases kind with
    | false =>
      rcases p3_acute_covers a b c p t ht₀ ht₁ hp with h | h
      · exact ⟨⟨false, c, lerp a b t, b⟩, by simp [p3Children], h⟩
      · exact ⟨⟨true, lerp a b t, c, a⟩, by simp [p3Children], h⟩
    | true =>
      rcases p3_gnomon_covers a b c p t ht₀ ht₁ hp with h | h | h
      · exact ⟨⟨true, lerp b c t, c, a⟩, by simp [p3Children], h⟩
      · exact ⟨⟨true, lerp b a t, lerp b c t, b⟩, by simp [p3Children], h⟩
      · exact ⟨⟨false, lerp b c t, lerp b a t, a⟩, by simp [p3Children], h⟩

inductive DescendantAt (step : Triangle → List Triangle) : Nat → Triangle → Triangle → Prop where
  | zero (root : Triangle) : DescendantAt step 0 root root
  | next {n : Nat} {root parent child : Triangle} :
      DescendantAt step n root parent → child ∈ step parent → DescendantAt step (n + 1) root child

@[expose] def triangleDeterminant (a b c : Point) : ℝ :=
  (a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x)

@[expose] def TriangleNondegenerate (tri : Triangle) : Prop :=
  triangleDeterminant tri.a tri.b tri.c ≠ 0

theorem triangle_determinant_swap (a b c : Point) :
    triangleDeterminant a c b = -triangleDeterminant a b c := by
  simp [triangleDeterminant]
  ring

theorem interior_determinant (p a b c : Point) (h : InTriangleInterior p a b c) :
    ∃ u : ℝ, 0 < u ∧ triangleDeterminant p b c = u * triangleDeterminant a b c := by
  rcases h with ⟨u, v, w, hu, hv, hw, hsum, hpx, hpy⟩
  refine ⟨u, hu, ?_⟩
  have heq : u = 1 - v - w := by linarith
  simp only [triangleDeterminant, hpx, hpy, heq]
  ring

theorem shared_seam_opposite_sides_disjoint (a d b c : Point)
    (hpos : 0 < triangleDeterminant a b c) (hneg : triangleDeterminant d b c < 0) :
    ∀ p, InTriangleInterior p a b c → InTriangleInterior p d b c → False := by
  intro p hl hr
  obtain ⟨u, hu, heq⟩ := interior_determinant p a b c hl
  obtain ⟨v, hv, heq'⟩ := interior_determinant p d b c hr
  have hp := mul_pos hu hpos
  have hn := mul_neg_of_pos_of_neg hv hneg
  linarith

theorem point_barycentric_across_seam (a d b c : Point)
    (hd : triangleDeterminant d b c ≠ 0) :
    ∃ u v w : ℝ,
      u = triangleDeterminant a b c / triangleDeterminant d b c ∧
      v = triangleDeterminant d a c / triangleDeterminant d b c ∧
      w = triangleDeterminant d b a / triangleDeterminant d b c ∧
      u + v + w = 1 ∧
      a.x = u * d.x + v * b.x + w * c.x ∧
      a.y = u * d.y + v * b.y + w * c.y := by
  let u := triangleDeterminant a b c / triangleDeterminant d b c
  let v := triangleDeterminant d a c / triangleDeterminant d b c
  let w := triangleDeterminant d b a / triangleDeterminant d b c
  refine ⟨u, v, w, rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals dsimp [u, v, w]
  all_goals field_simp
  all_goals unfold triangleDeterminant
  all_goals ring

theorem shared_edge_same_side_have_common_interior (a d b c : Point)
    (hsame : 0 < triangleDeterminant a b c * triangleDeterminant d b c) :
    ∃ p, InTriangleInterior p a b c ∧ InTriangleInterior p d b c := by
  have hdet : triangleDeterminant d b c ≠ 0 := by
    rcases mul_pos_iff.mp hsame with ⟨_, hd⟩ | ⟨_, hd⟩ <;> linarith
  obtain ⟨u, v, w, hu', _, _, hsum, hax, hay⟩ :=
    point_barycentric_across_seam a d b c hdet
  have hu : 0 < u := by
    rw [hu']
    apply div_pos_iff.mpr
    rcases mul_pos_iff.mp hsame with h | h
    · exact Or.inl h
    · exact Or.inr h
  let m : ℝ := 1 + |v| + |w|
  let ε : ℝ := 1 / (4 * m)
  have hm₀ : 0 < m := by positivity
  have hεpos : 0 < ε := by positivity
  have hεm : ε * m = 1 / 4 := by
    dsimp [ε]
    field_simp [ne_of_gt hm₀]
  have hεquarter : ε ≤ 1 / 4 := by
    have hm : 1 ≤ m := by dsimp [m]; linarith [abs_nonneg v, abs_nonneg w]
    have := mul_le_mul_of_nonneg_left hm hεpos.le
    linarith [hεm]
  have hεlt : ε < 1 := by linarith [hεquarter]
  have hvabs : |v| ≤ m := by dsimp [m]; linarith [abs_nonneg w]
  have hwabs : |w| ≤ m := by dsimp [m]; linarith [abs_nonneg v]
  have hev : ε * |v| ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hvabs hεpos.le
    linarith [hεm]
  have hew : ε * |w| ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hwabs hεpos.le
    linarith [hεm]
  have hvpos : 0 < ε * v + (1 - ε) / 2 := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le v) hεpos.le
    nlinarith [hev, hεquarter]
  have hwpos : 0 < ε * w + (1 - ε) / 2 := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le w) hεpos.le
    nlinarith [hew, hεquarter]
  let p : Point := ⟨ε * a.x + (1 - ε) / 2 * b.x + (1 - ε) / 2 * c.x,
    ε * a.y + (1 - ε) / 2 * b.y + (1 - ε) / 2 * c.y⟩
  refine ⟨p, ?_, ?_⟩
  · refine ⟨ε, (1 - ε) / 2, (1 - ε) / 2, hεpos, by linarith, by linarith,
      by ring, ?_, ?_⟩
    · rfl
    · rfl
  · refine ⟨ε * u, ε * v + (1 - ε) / 2, ε * w + (1 - ε) / 2,
      mul_pos hεpos hu, hvpos, hwpos, ?_, ?_, ?_⟩
    · nlinarith [hsum]
    · dsimp [p]
      rw [hax]
      ring
    · dsimp [p]
      rw [hay]
      ring

theorem disjoint_shared_edge_have_opposite_sides (a d b c : Point)
    (ha : triangleDeterminant a b c ≠ 0) (hd : triangleDeterminant d b c ≠ 0)
    (hdisjoint : ∀ p, InTriangleInterior p a b c →
      InTriangleInterior p d b c → False) :
    triangleDeterminant a b c * triangleDeterminant d b c < 0 := by
  have hne : triangleDeterminant a b c * triangleDeterminant d b c ≠ 0 :=
    mul_ne_zero ha hd
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact hneg
  · obtain ⟨p, hp, hq⟩ := shared_edge_same_side_have_common_interior a d b c hpos
    exact (hdisjoint p hp hq).elim

theorem nonzero_determinant_shares_sign (a d z : ℝ)
    (hopposite : a * d < 0) (hz : z ≠ 0) :
    0 < a * z ∨ 0 < d * z := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hd : 0 < d := by nlinarith
    rcases lt_trichotomy z 0 with hz' | hz' | hz'
    · exact Or.inl (mul_pos_of_neg_of_neg ha hz')
    · exact (hz hz').elim
    · exact Or.inr (mul_pos hd hz')
  · rw [ha] at hopposite
    norm_num at hopposite
  · have hd : d < 0 := by nlinarith
    rcases lt_trichotomy z 0 with hz' | hz' | hz'
    · exact Or.inr (mul_pos_of_neg_of_neg hd hz')
    · exact (hz hz').elim
    · exact Or.inl (mul_pos ha hz')

@[expose] def SameSeamSegment (left right : Triangle) : Prop :=
  (left.b = right.b ∧ left.c = right.c) ∨ (left.b = right.c ∧ left.c = right.b)

theorem ordered_seam_partner_opposite_sides (tris : List Triangle)
    (hnd : ∀ tri ∈ tris, TriangleNondegenerate tri)
    (hdisjoint : ∀ left right, left ∈ tris → right ∈ tris → left ≠ right →
      ∀ p, InTriangleInterior p left.a left.b left.c →
        InTriangleInterior p right.a right.b right.c → False)
    (left right : Triangle) (hl : left ∈ tris) (hr : right ∈ tris)
    (hne : left ≠ right) (hs : left.b = right.b ∧ left.c = right.c) :
    triangleDeterminant left.a left.b left.c *
      triangleDeterminant right.a left.b left.c < 0 := by
  have hln := hnd left hl
  have hrn := hnd right hr
  have hrn' : triangleDeterminant right.a left.b left.c ≠ 0 := by
    rw [hs.1, hs.2]
    exact hrn
  apply disjoint_shared_edge_have_opposite_sides left.a right.a left.b left.c hln hrn'
  intro p hp hq
  exact hdisjoint left right hl hr hne p hp (by simpa [hs.1, hs.2] using hq)

theorem seam_at_most_two_of_pairwise_disjoint (tris : List Triangle)
    (hnd : ∀ tri ∈ tris, TriangleNondegenerate tri)
    (hdisjoint : ∀ left right, left ∈ tris → right ∈ tris → left ≠ right →
      ∀ p, InTriangleInterior p left.a left.b left.c →
        InTriangleInterior p right.a right.b right.c → False)
    (tri partner other : Triangle)
    (htri : tri ∈ tris) (hpartner : partner ∈ tris) (hother : other ∈ tris)
    (hne : tri ≠ partner) (hs : tri.b = partner.b ∧ tri.c = partner.c)
    (ho : SameSeamSegment tri other) : other = tri ∨ other = partner := by
  by_contra hall
  push Not at hall
  have hon := hnd other hother
  have hop := ordered_seam_partner_opposite_sides tris hnd hdisjoint tri partner
    htri hpartner hne hs
  rcases ho with horder | hreverse
  · have hz : triangleDeterminant other.a tri.b tri.c ≠ 0 := by
      rw [horder.1, horder.2]
      exact hon
    rcases nonzero_determinant_shares_sign _ _ _ hop hz with htriSide | hpartnerSide
    · obtain ⟨p, hp, hq⟩ := shared_edge_same_side_have_common_interior tri.a other.a
        tri.b tri.c htriSide
      exact hdisjoint tri other htri hother hall.1.symm p hp
        (by simpa [horder.1, horder.2] using hq)
    · obtain ⟨p, hp, hq⟩ := shared_edge_same_side_have_common_interior partner.a other.a
        tri.b tri.c hpartnerSide
      exact hdisjoint partner other hpartner hother hall.2.symm p
        (by simpa [hs.1, hs.2] using hp)
        (by simpa [horder.1, horder.2] using hq)
  · have hz' : triangleDeterminant other.a tri.c tri.b ≠ 0 := by
      rw [hreverse.2, hreverse.1]
      exact hon
    have hz : triangleDeterminant other.a tri.b tri.c ≠ 0 := by
      rw [triangle_determinant_swap]
      exact neg_ne_zero.mpr hz'
    rcases nonzero_determinant_shares_sign _ _ _ hop hz with htriSide | hpartnerSide
    · obtain ⟨p, hp, hq⟩ := shared_edge_same_side_have_common_interior tri.a other.a
        tri.b tri.c htriSide
      have hq' : InTriangleInterior p other.a other.b other.c := by
        simpa [hreverse.2.symm, hreverse.1.symm] using interior_swap hq
      exact hdisjoint tri other htri hother hall.1.symm p hp hq'
    · obtain ⟨p, hp, hq⟩ := shared_edge_same_side_have_common_interior partner.a other.a
        tri.b tri.c hpartnerSide
      have hp' : InTriangleInterior p partner.a partner.b partner.c := by
        simpa [hs.1, hs.2] using hp
      have hq' : InTriangleInterior p other.a other.b other.c := by
        simpa [hreverse.2.symm, hreverse.1.symm] using interior_swap hq
      exact hdisjoint partner other hpartner hother hall.2.symm p hp' hq'

theorem p2_step_nondegenerate (tri child : Triangle) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (htri : TriangleNondegenerate tri) (hmem : child ∈ p2Children tri t) :
    TriangleNondegenerate child := by
  have ht : t ≠ 0 := ne_of_gt ht₀
  have ho : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht₁)
  cases tri with
  | mk kind a b c =>
    change triangleDeterminant a b c ≠ 0 at htri
    cases kind with
    | false =>
      simp [p2Children] at hmem
      rcases hmem with rfl | rfl | rfl
      · change triangleDeterminant (lerp b c t) (lerp a b t) b ≠ 0
        have hid : triangleDeterminant (lerp b c t) (lerp a b t) b =
            t * (1 - t) * triangleDeterminant a b c := by
          simp [triangleDeterminant, lerp]; ring
        rw [hid]
        exact mul_ne_zero (mul_ne_zero ht ho) htri
      · change triangleDeterminant (lerp a b t) a (lerp b c t) ≠ 0
        have hid : triangleDeterminant (lerp a b t) a (lerp b c t) =
            -(t * t) * triangleDeterminant a b c := by
          simp [triangleDeterminant, lerp]; ring
        rw [hid]
        exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht ht)) htri
      · change triangleDeterminant c a (lerp b c t) ≠ 0
        have hid : triangleDeterminant c a (lerp b c t) =
            (1 - t) * triangleDeterminant a b c := by
          simp [triangleDeterminant, lerp]; ring
        rw [hid]
        exact mul_ne_zero ho htri
    | true =>
      simp [p2Children] at hmem
      rcases hmem with rfl | rfl
      · change triangleDeterminant b (lerp c a t) a ≠ 0
        have hid : triangleDeterminant b (lerp c a t) a =
            (1 - t) * triangleDeterminant a b c := by
          simp [triangleDeterminant, lerp]; ring
        rw [hid]
        exact mul_ne_zero ho htri
      · change triangleDeterminant (lerp c a t) c b ≠ 0
        have hid : triangleDeterminant (lerp c a t) c b =
            -t * triangleDeterminant a b c := by
          simp [triangleDeterminant, lerp]; ring
        rw [hid]
        exact mul_ne_zero (neg_ne_zero.mpr ht) htri

theorem p3_step_nondegenerate (tri child : Triangle) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (htri : TriangleNondegenerate tri) (hmem : child ∈ p3Children tri t) :
    TriangleNondegenerate child := by
  have ht : t ≠ 0 := ne_of_gt ht₀
  have ho : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht₁)
  cases tri with
  | mk kind a b c =>
    change triangleDeterminant a b c ≠ 0 at htri
    cases kind with
    | false =>
      simp [p3Children] at hmem
      rcases hmem with rfl | rfl
      · change triangleDeterminant c (lerp a b t) b ≠ 0
        have hid : triangleDeterminant c (lerp a b t) b =
            (1 - t) * triangleDeterminant a b c := by
          simp [triangleDeterminant, lerp]; ring
        rw [hid]
        exact mul_ne_zero ho htri
      · change triangleDeterminant (lerp a b t) c a ≠ 0
        have hid : triangleDeterminant (lerp a b t) c a =
            t * triangleDeterminant a b c := by
          simp [triangleDeterminant, lerp]; ring
        rw [hid]
        exact mul_ne_zero ht htri
    | true =>
      simp [p3Children] at hmem
      rcases hmem with rfl | rfl | rfl
      · change triangleDeterminant (lerp b c t) c a ≠ 0
        have hid : triangleDeterminant (lerp b c t) c a =
            (1 - t) * triangleDeterminant a b c := by
          simp [triangleDeterminant, lerp]; ring
        rw [hid]
        exact mul_ne_zero ho htri
      · change triangleDeterminant (lerp b a t) (lerp b c t) b ≠ 0
        have hid : triangleDeterminant (lerp b a t) (lerp b c t) b =
            -(t * t) * triangleDeterminant a b c := by
          simp [triangleDeterminant, lerp]; ring
        rw [hid]
        exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht ht)) htri
      · change triangleDeterminant (lerp b c t) (lerp b a t) a ≠ 0
        have hid : triangleDeterminant (lerp b c t) (lerp b a t) a =
            -(t * (1 - t)) * triangleDeterminant a b c := by
          simp [triangleDeterminant, lerp]; ring
        rw [hid]
        exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht ho)) htri

theorem descendant_nondegenerate {step : Triangle → List Triangle}
    {root child : Triangle} {n : Nat} (hroot : TriangleNondegenerate root)
    (hstep : ∀ parent next, TriangleNondegenerate parent →
      next ∈ step parent → TriangleNondegenerate next)
    (hdesc : DescendantAt step n root child) : TriangleNondegenerate child := by
  induction hdesc with
  | zero => exact hroot
  | next _ hmem ih => exact hstep _ _ (ih hroot) hmem

theorem p2_step_interior (tri child : Triangle) (p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hmem : child ∈ p2Children tri t)
    (h : InTriangleInterior p child.a child.b child.c) :
    InTriangleInterior p tri.a tri.b tri.c := by
  cases tri with
  | mk kind a b c =>
    cases kind with
    | false =>
      simp [p2Children] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact interior_rotate (interior_rotate
          (edge_split_right_interior ht₀ ht₁
            (interior_rotate (interior_rotate (edge_split_left_interior ht₀ ht₁ h)))))
      · exact interior_rotate (interior_rotate
          (edge_split_right_interior ht₀ ht₁
            (interior_rotate (interior_rotate
              (edge_split_right_interior ht₀ ht₁ (interior_swap h))))))
      · exact interior_rotate (interior_rotate
          (edge_split_left_interior ht₀ ht₁ (interior_rotate h)))
    | true =>
      simp [p2Children] at hmem
      rcases hmem with rfl | rfl
      · exact interior_rotate (edge_split_left_interior ht₀ ht₁ h)
      · exact interior_rotate (edge_split_right_interior ht₀ ht₁ (interior_swap h))

theorem p3_step_interior (tri child : Triangle) (p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hmem : child ∈ p3Children tri t)
    (h : InTriangleInterior p child.a child.b child.c) :
    InTriangleInterior p tri.a tri.b tri.c := by
  cases tri with
  | mk kind a b c =>
    cases kind with
    | false =>
      simp [p3Children] at hmem
      rcases hmem with rfl | rfl
      · exact edge_split_left_interior ht₀ ht₁ h
      · exact edge_split_right_interior ht₀ ht₁ h
    | true =>
      simp [p3Children] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact interior_rotate (interior_rotate
          (edge_split_left_interior ht₀ ht₁ (interior_rotate (interior_rotate h))))
      · exact interior_rotate (interior_rotate
          (edge_split_right_interior ht₀ ht₁ (interior_second_split_left ht₀ ht₁ h)))
      · exact interior_rotate (interior_rotate
          (edge_split_right_interior ht₀ ht₁ (interior_second_split_right ht₀ ht₁ h)))

theorem descendant_interior (step : Triangle → List Triangle)
    (hstep : ∀ parent child p, child ∈ step parent →
      InTriangleInterior p child.a child.b child.c →
      InTriangleInterior p parent.a parent.b parent.c)
    {n : Nat} {root child : Triangle} (hdesc : DescendantAt step n root child)
    {p : Point} (h : InTriangleInterior p child.a child.b child.c) :
    InTriangleInterior p root.a root.b root.c := by
  induction hdesc with
  | zero => exact h
  | next _ hmem ih => exact ih (hstep _ _ _ hmem h)

theorem descendants_of_disjoint_interiors (step : Triangle → List Triangle)
    (hstep : ∀ parent child p, child ∈ step parent →
      InTriangleInterior p child.a child.b child.c →
      InTriangleInterior p parent.a parent.b parent.c)
    {n m : Nat} {left right x y : Triangle}
    (hx : DescendantAt step n left x) (hy : DescendantAt step m right y)
    (hdisjoint : ∀ p, InTriangleInterior p left.a left.b left.c →
      InTriangleInterior p right.a right.b right.c → False) :
    ∀ p, InTriangleInterior p x.a x.b x.c →
      InTriangleInterior p y.a y.b y.c → False := by
  intro p h₁ h₂
  exact hdisjoint p (descendant_interior step hstep hx h₁)
    (descendant_interior step hstep hy h₂)

/-- Local sibling disjointness and interior containment imply disjointness at
    every finite level, provided the sibling condition holds for reachable parents. -/
theorem finite_level_interiors_disjoint (step : Triangle → List Triangle)
    (root : Triangle)
    (hstep : ∀ parent child p, child ∈ step parent →
      InTriangleInterior p child.a child.b child.c →
      InTriangleInterior p parent.a parent.b parent.c)
    (hlocal : ∀ {n parent}, DescendantAt step n root parent →
      ∀ left right, left ∈ step parent → right ∈ step parent → left ≠ right →
        ∀ p, InTriangleInterior p left.a left.b left.c →
          InTriangleInterior p right.a right.b right.c → False) :
    ∀ n x y, DescendantAt step n root x → DescendantAt step n root y → x ≠ y →
      ∀ p, InTriangleInterior p x.a x.b x.c →
        InTriangleInterior p y.a y.b y.c → False := by
  classical
  intro n
  induction n with
  | zero =>
    intro x y hx hy hne
    cases hx
    cases hy
    exact (hne rfl).elim
  | succ n ih =>
    intro x y hx hy hne p h₁ h₂
    cases hx with
    | @next _ _ left _ hxp hxm =>
      cases hy with
      | @next _ _ right _ hyp hym =>
        by_cases hparent : left = right
        · subst right
          exact hlocal hxp x y hxm hym hne p h₁ h₂
        · exact ih _ _ hxp hyp hparent p
            (hstep _ _ _ hxm h₁) (hstep _ _ _ hym h₂)

theorem p2_siblings_disjoint (parent left right : Triangle) (p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hdet : (parent.a.x - parent.c.x) * (parent.b.y - parent.c.y) -
      (parent.a.y - parent.c.y) * (parent.b.x - parent.c.x) ≠ 0)
    (hl : left ∈ p2Children parent t) (hr : right ∈ p2Children parent t)
    (hne : left ≠ right) (h₁ : InTriangleInterior p left.a left.b left.c)
    (h₂ : InTriangleInterior p right.a right.b right.c) : False := by
  cases parent with
  | mk kind a b c =>
    cases kind with
    | false =>
      simp [p2Children] at hl hr
      rcases hl with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
      all_goals first
        | exact (hne rfl).elim
        | exact p2_kite_first_second_disjoint a b c p t ht₀ ht₁ hdet h₁ h₂
        | exact p2_kite_first_second_disjoint a b c p t ht₀ ht₁ hdet h₂ h₁
        | exact p2_kite_first_third_disjoint a b c p t ht₀ ht₁ hdet h₁ h₂
        | exact p2_kite_first_third_disjoint a b c p t ht₀ ht₁ hdet h₂ h₁
        | exact p2_kite_second_third_disjoint a b c p t ht₀ ht₁ hdet h₁ h₂
        | exact p2_kite_second_third_disjoint a b c p t ht₀ ht₁ hdet h₂ h₁
    | true =>
      simp [p2Children] at hl hr
      rcases hl with rfl | rfl <;> rcases hr with rfl | rfl
      all_goals first
        | exact (hne rfl).elim
        | exact p2_dart_interiors_disjoint a b c p t ht₀ ht₁ hdet h₁ h₂
        | exact p2_dart_interiors_disjoint a b c p t ht₀ ht₁ hdet h₂ h₁

theorem p3_siblings_disjoint (parent left right : Triangle) (p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hdet : (parent.a.x - parent.c.x) * (parent.b.y - parent.c.y) -
      (parent.a.y - parent.c.y) * (parent.b.x - parent.c.x) ≠ 0)
    (hl : left ∈ p3Children parent t) (hr : right ∈ p3Children parent t)
    (hne : left ≠ right) (h₁ : InTriangleInterior p left.a left.b left.c)
    (h₂ : InTriangleInterior p right.a right.b right.c) : False := by
  cases parent with
  | mk kind a b c =>
    cases kind with
    | false =>
      simp [p3Children] at hl hr
      rcases hl with rfl | rfl <;> rcases hr with rfl | rfl
      all_goals first
        | exact (hne rfl).elim
        | exact p3_acute_interiors_disjoint a b c p t ht₀ ht₁ hdet h₁ h₂
        | exact p3_acute_interiors_disjoint a b c p t ht₀ ht₁ hdet h₂ h₁
    | true =>
      simp [p3Children] at hl hr
      rcases hl with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
      all_goals first
        | exact (hne rfl).elim
        | exact p3_gnomon_first_second_disjoint a b c p t ht₀ ht₁ hdet h₁ h₂
        | exact p3_gnomon_first_second_disjoint a b c p t ht₀ ht₁ hdet h₂ h₁
        | exact p3_gnomon_first_third_disjoint a b c p t ht₀ ht₁ hdet h₁ h₂
        | exact p3_gnomon_first_third_disjoint a b c p t ht₀ ht₁ hdet h₂ h₁
        | exact p3_gnomon_second_third_disjoint a b c p t ht₀ ht₁ hdet h₁ h₂
        | exact p3_gnomon_second_third_disjoint a b c p t ht₀ ht₁ hdet h₂ h₁

theorem p2_finite_levels_disjoint (root : Triangle) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hroot : TriangleNondegenerate root) :
    ∀ n x y, DescendantAt (fun tri => p2Children tri t) n root x →
      DescendantAt (fun tri => p2Children tri t) n root y → x ≠ y →
      ∀ p, InTriangleInterior p x.a x.b x.c →
        InTriangleInterior p y.a y.b y.c → False :=
  finite_level_interiors_disjoint (fun tri => p2Children tri t) root
    (fun parent child p hm h => p2_step_interior parent child p t ht₀ ht₁ hm h)
    (fun hparent left right hl hr hne p h₁ h₂ =>
      p2_siblings_disjoint _ left right p t ht₀ ht₁
        (descendant_nondegenerate hroot
          (fun parent child hv hm => p2_step_nondegenerate parent child t ht₀ ht₁ hv hm)
          hparent) hl hr hne h₁ h₂)

theorem p3_finite_levels_disjoint (root : Triangle) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hroot : TriangleNondegenerate root) :
    ∀ n x y, DescendantAt (fun tri => p3Children tri t) n root x →
      DescendantAt (fun tri => p3Children tri t) n root y → x ≠ y →
      ∀ p, InTriangleInterior p x.a x.b x.c →
        InTriangleInterior p y.a y.b y.c → False :=
  finite_level_interiors_disjoint (fun tri => p3Children tri t) root
    (fun parent child p hm h => p3_step_interior parent child p t ht₀ ht₁ hm h)
    (fun hparent left right hl hr hne p h₁ h₂ =>
      p3_siblings_disjoint _ left right p t ht₀ ht₁
        (descendant_nondegenerate hroot
          (fun parent child hv hm => p3_step_nondegenerate parent child t ht₀ ht₁ hv hm)
          hparent) hl hr hne h₁ h₂)

/-- Disjoint seed triangles give disjoint descendant interiors across the patch. -/
theorem finite_patch_interiors_disjoint (step : Triangle → List Triangle)
    (roots : Set Triangle)
    (hstep : ∀ parent child p, child ∈ step parent →
      InTriangleInterior p child.a child.b child.c →
      InTriangleInterior p parent.a parent.b parent.c)
    (hwithin : ∀ root ∈ roots, ∀ n x y, DescendantAt step n root x →
      DescendantAt step n root y → x ≠ y → ∀ p,
      InTriangleInterior p x.a x.b x.c → InTriangleInterior p y.a y.b y.c → False)
    (hbetween : ∀ left ∈ roots, ∀ right ∈ roots, left ≠ right → ∀ p,
      InTriangleInterior p left.a left.b left.c →
      InTriangleInterior p right.a right.b right.c → False)
    {n : Nat} {left right x y : Triangle} (hl : left ∈ roots) (hr : right ∈ roots)
    (hx : DescendantAt step n left x) (hy : DescendantAt step n right y)
    (hne : left ≠ right ∨ x ≠ y) :
    ∀ p, InTriangleInterior p x.a x.b x.c →
      InTriangleInterior p y.a y.b y.c → False := by
  by_cases heq : left = right
  · subst right
    have hxy : x ≠ y := hne.resolve_left (not_not_intro rfl)
    exact hwithin left hl n x y hx hy hxy
  · exact descendants_of_disjoint_interiors step hstep hx hy (hbetween left hl right hr heq)

theorem p2_finite_patch_disjoint (roots : Set Triangle) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hvalid : ∀ root ∈ roots, TriangleNondegenerate root)
    (hdisjoint : ∀ left ∈ roots, ∀ right ∈ roots, left ≠ right → ∀ p,
      InTriangleInterior p left.a left.b left.c →
      InTriangleInterior p right.a right.b right.c → False)
    {n : Nat} {left right x y : Triangle} (hl : left ∈ roots) (hr : right ∈ roots)
    (hx : DescendantAt (fun tri => p2Children tri t) n left x)
    (hy : DescendantAt (fun tri => p2Children tri t) n right y)
    (hne : left ≠ right ∨ x ≠ y) :
    ∀ p, InTriangleInterior p x.a x.b x.c →
      InTriangleInterior p y.a y.b y.c → False :=
  finite_patch_interiors_disjoint (fun tri => p2Children tri t) roots
    (fun parent child p hm h => p2_step_interior parent child p t ht₀ ht₁ hm h)
    (fun root hr => p2_finite_levels_disjoint root t ht₀ ht₁ (hvalid root hr))
    hdisjoint hl hr hx hy hne

theorem p3_finite_patch_disjoint (roots : Set Triangle) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hvalid : ∀ root ∈ roots, TriangleNondegenerate root)
    (hdisjoint : ∀ left ∈ roots, ∀ right ∈ roots, left ≠ right → ∀ p,
      InTriangleInterior p left.a left.b left.c →
      InTriangleInterior p right.a right.b right.c → False)
    {n : Nat} {left right x y : Triangle} (hl : left ∈ roots) (hr : right ∈ roots)
    (hx : DescendantAt (fun tri => p3Children tri t) n left x)
    (hy : DescendantAt (fun tri => p3Children tri t) n right y)
    (hne : left ≠ right ∨ x ≠ y) :
    ∀ p, InTriangleInterior p x.a x.b x.c →
      InTriangleInterior p y.a y.b y.c → False :=
  finite_patch_interiors_disjoint (fun tri => p3Children tri t) roots
    (fun parent child p hm h => p3_step_interior parent child p t ht₀ ht₁ hm h)
    (fun root hr => p3_finite_levels_disjoint root t ht₀ ht₁ (hvalid root hr))
    hdisjoint hl hr hx hy hne

theorem finite_levels_cover (step : Triangle → List Triangle)
    (hstep : ∀ tri p, InTriangle p tri.a tri.b tri.c →
      ∃ child ∈ step tri, InTriangle p child.a child.b child.c)
    (root : Triangle) (p : Point) (hp : InTriangle p root.a root.b root.c) (n : Nat) :
    ∃ child, DescendantAt step n root child ∧ InTriangle p child.a child.b child.c := by
  induction n with
  | zero => exact ⟨root, DescendantAt.zero root, hp⟩
  | succ n ih =>
    obtain ⟨parent, hdesc, hparent⟩ := ih
    obtain ⟨child, hmem, hchild⟩ := hstep parent p hparent
    exact ⟨child, DescendantAt.next hdesc hmem, hchild⟩

theorem p2_finite_levels_cover (root : Triangle) (p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p root.a root.b root.c) (n : Nat) :
    ∃ child, DescendantAt (fun tri => p2Children tri t) n root child ∧
      InTriangle p child.a child.b child.c :=
  finite_levels_cover (fun tri => p2Children tri t)
    (fun tri point h => p2_step_covers tri point t ht₀ ht₁ h) root p hp n

theorem p3_finite_levels_cover (root : Triangle) (p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p root.a root.b root.c) (n : Nat) :
    ∃ child, DescendantAt (fun tri => p3Children tri t) n root child ∧
      InTriangle p child.a child.b child.c :=
  finite_levels_cover (fun tri => p3Children tri t)
    (fun tri point h => p3_step_covers tri point t ht₀ ht₁ h) root p hp n

theorem pruned_step_covers (step : Triangle → List Triangle) (target : Box)
    (hstep : ∀ tri p, InTriangle p tri.a tri.b tri.c →
      ∃ child ∈ step tri, InTriangle p child.a child.b child.c)
    (tri : Triangle) (p : Point) (hp : InTriangle p tri.a tri.b tri.c)
    (ht : InBox p target) :
    ∃ child ∈ prunedChildren step target tri, InTriangle p child.a child.b child.c := by
  classical
  obtain ⟨child, hm, hc⟩ := hstep tri p hp
  refine ⟨child, ?_, hc⟩
  simp only [prunedChildren, List.mem_filter, decide_eq_true_eq]
  exact ⟨hm, target_point_keeps_triangle hc ht⟩

theorem pruned_finite_levels_cover (step : Triangle → List Triangle) (target : Box)
    (hstep : ∀ tri p, InTriangle p tri.a tri.b tri.c →
      ∃ child ∈ step tri, InTriangle p child.a child.b child.c)
    (root : Triangle) (p : Point) (hp : InTriangle p root.a root.b root.c)
    (ht : InBox p target) (n : Nat) :
    ∃ child, DescendantAt (prunedChildren step target) n root child ∧
      InTriangle p child.a child.b child.c := by
  induction n with
  | zero => exact ⟨root, DescendantAt.zero root, hp⟩
  | succ n ih =>
    obtain ⟨parent, hdesc, hparent⟩ := ih
    obtain ⟨child, hmem, hchild⟩ := pruned_step_covers step target hstep parent p hparent ht
    exact ⟨child, DescendantAt.next hdesc hmem, hchild⟩

theorem pruned_descendant_unpruned {step : Triangle → List Triangle} {target : Box}
    {root child : Triangle} {n : Nat}
    (hdesc : DescendantAt (prunedChildren step target) n root child) :
    DescendantAt step n root child := by
  classical
  induction hdesc with
  | zero => exact DescendantAt.zero _
  | next _ hmem ih =>
    apply DescendantAt.next ih
    simp only [prunedChildren, List.mem_filter, decide_eq_true_eq] at hmem
    exact hmem.1

theorem pruned_descendant_of_common_box_point {step : Triangle → List Triangle}
    {target : Box}
    (hstep : ∀ parent, TriangleInBox parent (triangleBoundingBox parent) →
      ∀ child ∈ step parent, TriangleInBox child (triangleBoundingBox parent))
    {root child : Triangle} {n : Nat} (hdesc : DescendantAt step n root child)
    {p : Point} (hp : InBox p target) (hc : InBox p (triangleBoundingBox child)) :
    DescendantAt (prunedChildren step target) n root child := by
  classical
  induction hdesc with
  | zero => exact DescendantAt.zero _
  | @next n root parent child hprev hmem ih =>
    have hpParent : InBox p (triangleBoundingBox parent) :=
      triangle_bounding_box_subset
        (hstep parent (triangle_in_bounding_box parent) child hmem) hc
    apply DescendantAt.next (ih hpParent)
    simp only [prunedChildren, List.mem_filter, decide_eq_true_eq]
    refine ⟨hmem, ?_⟩
    intro hd
    exact disjoint_boxes_no_common_point hd p hc hp

theorem pruned_descendant_iff {step : Triangle → List Triangle} {target : Box}
    (htarget : ValidBox target)
    (hstep : ∀ parent, TriangleInBox parent (triangleBoundingBox parent) →
      ∀ child ∈ step parent, TriangleInBox child (triangleBoundingBox parent))
    {root child : Triangle} {n : Nat} :
    DescendantAt (prunedChildren step target) (n + 1) root child ↔
      DescendantAt step (n + 1) root child ∧
        ¬ BoxesDisjoint (triangleBoundingBox child) target := by
  classical
  constructor
  · intro hdesc
    refine ⟨pruned_descendant_unpruned hdesc, ?_⟩
    cases hdesc with
    | next _ hmem =>
      simp only [prunedChildren, List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.2
  · rintro ⟨hdesc, hmeet⟩
    obtain ⟨p, hc, hp⟩ := nondisjoint_boxes_have_common_point
      (triangle_bounding_box_valid child) htarget hmeet
    exact pruned_descendant_of_common_box_point hstep hdesc hp hc

theorem p2_pruned_descendant_iff {target : Box} (htarget : ValidBox target)
    {root child : Triangle} {n : Nat} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    DescendantAt (prunedChildren (fun tri => p2Children tri t) target) (n + 1) root child ↔
      DescendantAt (fun tri => p2Children tri t) (n + 1) root child ∧
        ¬ BoxesDisjoint (triangleBoundingBox child) target :=
  pruned_descendant_iff htarget (fun _ hp => p2_children_in_box hp ht₀ ht₁)

theorem p3_pruned_descendant_iff {target : Box} (htarget : ValidBox target)
    {root child : Triangle} {n : Nat} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    DescendantAt (prunedChildren (fun tri => p3Children tri t) target) (n + 1) root child ↔
      DescendantAt (fun tri => p3Children tri t) (n + 1) root child ∧
        ¬ BoxesDisjoint (triangleBoundingBox child) target :=
  pruned_descendant_iff htarget (fun _ hp => p3_children_in_box hp ht₀ ht₁)

/-- A bounded visible half retains an exact shared-vertex partner through pruning. -/
theorem shared_vertex_partner_survives_pruning
    {step : Triangle → List Triangle} {root visible partner : Triangle}
    {target : Box} {margin : ℝ} {n : Nat} {p : Point}
    (hstep : ∀ parent, TriangleInBox parent (triangleBoundingBox parent) →
      ∀ child ∈ step parent, TriangleInBox child (triangleBoundingBox parent))
    (hm : 0 ≤ margin)
    (ha : InBox visible.a ⟨visible.b.x - margin, visible.b.y - margin,
      visible.b.x + margin, visible.b.y + margin⟩)
    (hc : InBox visible.c ⟨visible.b.x - margin, visible.b.y - margin,
      visible.b.x + margin, visible.b.y + margin⟩)
    (hp : InTriangle p visible.a visible.b visible.c) (hvisible : InBox p target)
    (hshared : visible.b = partner.b ∨ visible.b = partner.c)
    (hdesc : DescendantAt step n root partner) :
    DescendantAt (prunedChildren step (ExpandBox target margin)) n root partner := by
  have hhalo : InBox visible.b (ExpandBox target margin) :=
    shared_vertex_in_halo hm ha hc hp hvisible
  have hbox : InBox visible.b (triangleBoundingBox partner) := by
    rcases hshared with h | h
    · rw [h]
      exact (triangle_in_bounding_box partner).2.1
    · rw [h]
      exact (triangle_in_bounding_box partner).2.2
  exact pruned_descendant_of_common_box_point hstep hdesc hhalo hbox

theorem p2_pruned_finite_levels_cover (root : Triangle) (target : Box) (p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p root.a root.b root.c)
    (ht : InBox p target) (n : Nat) :
    ∃ child, DescendantAt (prunedChildren (fun tri => p2Children tri t) target) n root child ∧
      InTriangle p child.a child.b child.c :=
  pruned_finite_levels_cover (fun tri => p2Children tri t) target
    (fun tri point h => p2_step_covers tri point t ht₀ ht₁ h) root p hp ht n

theorem p3_pruned_finite_levels_cover (root : Triangle) (target : Box) (p : Point) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (hp : InTriangle p root.a root.b root.c)
    (ht : InBox p target) (n : Nat) :
    ∃ child, DescendantAt (prunedChildren (fun tri => p3Children tri t) target) n root child ∧
      InTriangle p child.a child.b child.c :=
  pruned_finite_levels_cover (fun tri => p3Children tri t) target
    (fun tri point h => p3_step_covers tri point t ht₀ ht₁ h) root p hp ht n

end TessellaProofs
