module

public import TessellaProofs.WheelBoundary

@[expose] public section

namespace TessellaProofs

structure PointAffine where
  xx : ℝ
  xy : ℝ
  yx : ℝ
  yy : ℝ
  tx : ℝ
  ty : ℝ

def PointAffine.apply (f : PointAffine) (p : Point) : Point :=
  ⟨f.xx * p.x + f.xy * p.y + f.tx, f.yx * p.x + f.yy * p.y + f.ty⟩

def PointAffine.triangle (f : PointAffine) (tri : Triangle) : Triangle :=
  ⟨tri.kind, f.apply tri.a, f.apply tri.b, f.apply tri.c⟩

theorem PointAffine.apply_lerp (f : PointAffine) (a b : Point) (t : ℝ) :
    f.apply (lerp a b t) = lerp (f.apply a) (f.apply b) t := by
  cases a; cases b
  change Point.mk _ _ = Point.mk _ _
  congr 1 <;> simp [PointAffine.apply, lerp] <;> ring

theorem PointAffine.children_p2 (f : PointAffine) (tri : Triangle) (t : ℝ) :
    (p2Children tri t).map f.triangle = p2Children (f.triangle tri) t := by
  cases tri with
  | mk kind a b c =>
    cases kind <;> simp [p2Children, PointAffine.triangle, PointAffine.apply_lerp]

theorem PointAffine.children_p3 (f : PointAffine) (tri : Triangle) (t : ℝ) :
    (p3Children tri t).map f.triangle = p3Children (f.triangle tri) t := by
  cases tri with
  | mk kind a b c =>
    cases kind <;> simp [p3Children, PointAffine.triangle, PointAffine.apply_lerp]

theorem PointAffine.descendant (f : PointAffine) (step : Triangle → List Triangle)
    (hstep : ∀ tri, (step tri).map f.triangle = step (f.triangle tri))
    (n : ℕ) (root child : Triangle) (hd : DescendantAt step n root child) :
    DescendantAt step n (f.triangle root) (f.triangle child) := by
  induction hd with
  | zero => exact DescendantAt.zero _
  | next hp hc ih =>
    refine DescendantAt.next ih ?_
    rw [← hstep]
    exact List.mem_map.mpr ⟨_, hc, rfl⟩

noncomputable def p2Similarity (scale rotation : ℝ) : PointAffine :=
  ⟨scale * Real.cos rotation, -scale * Real.sin rotation,
    scale * Real.sin rotation, scale * Real.cos rotation, 0, 0⟩

theorem p2_similarity_wheel_ray (scale rotation angle : ℝ) :
    (p2Similarity scale rotation).apply (wheelRay 1 angle) =
      wheelRay scale (angle + rotation) := by
  simp only [p2Similarity, PointAffine.apply, wheelRay, one_mul, neg_mul]
  rw [Real.cos_add, Real.sin_add]
  congr 1 <;> simp <;> ring

theorem p2_similarity_wheel_triangle (scale rotation axisRotation : ℝ)
    (i : ℕ) (positive : Bool) :
    (p2Similarity scale rotation).triangle
      (p2WheelTriangle 1 axisRotation i positive) =
      p2WheelTriangle scale (axisRotation + rotation) i positive := by
  unfold PointAffine.triangle p2WheelTriangle
  dsimp
  have hzero : (p2Similarity scale rotation).apply wheelOrigin = wheelOrigin := by
    simp [p2Similarity, PointAffine.apply, wheelOrigin]
  rw [p2_similarity_wheel_ray, hzero, p2_similarity_wheel_ray]
  congr 2 <;> ring

theorem p2_similarity_determinant (scale rotation : ℝ) (a b c : Point) :
    triangleDeterminant ((p2Similarity scale rotation).apply a)
        ((p2Similarity scale rotation).apply b) ((p2Similarity scale rotation).apply c) =
      scale ^ 2 * triangleDeterminant a b c := by
  simp [p2Similarity, PointAffine.apply, triangleDeterminant]
  have h := Real.sin_sq_add_cos_sq rotation
  linear_combination scale ^ 2 *
    ((a.x - c.x) * (b.y - c.y) - (a.y - c.y) * (b.x - c.x)) * h

theorem p2_similarity_triangle_in_half_plane (scale rotation : ℝ) (_hs : 0 ≤ scale)
    (line1 line2 : Point) (tri : Triangle) (h : TriangleInHalfPlane line1 line2 tri) :
    TriangleInHalfPlane ((p2Similarity scale rotation).apply line1)
      ((p2Similarity scale rotation).apply line2)
      ((p2Similarity scale rotation).triangle tri) := by
  rcases h with ⟨ha, hb, hc⟩
  simp only [TriangleInHalfPlane, PointAffine.triangle, p2_similarity_determinant]
  exact ⟨mul_nonneg (sq_nonneg scale) ha, mul_nonneg (sq_nonneg scale) hb,
    mul_nonneg (sq_nonneg scale) hc⟩

theorem p2_descendant_similarity (scale rotation axisRotation : ℝ)
    (i : ℕ) (positive : Bool) (n : ℕ) (tri : Triangle)
    (hd : DescendantAt (fun x => p2Children x inverseGoldenRatio) n
      (p2WheelTriangle 1 axisRotation i positive) tri) :
    DescendantAt (fun x => p2Children x inverseGoldenRatio) n
      (p2WheelTriangle scale (axisRotation + rotation) i positive)
      ((p2Similarity scale rotation).triangle tri) := by
  have hs := PointAffine.descendant (p2Similarity scale rotation)
    (fun x => p2Children x inverseGoldenRatio)
    (fun x => PointAffine.children_p2 (p2Similarity scale rotation) x inverseGoldenRatio)
    n _ _ hd
  rw [p2_similarity_wheel_triangle] at hs
  exact hs

theorem p3_similarity_wheel_triangle (scale rotation axisRotation : ℝ) (i : ℕ) :
    (p2Similarity scale rotation).triangle
      (p3WheelTriangle 1 axisRotation i) =
      p3WheelTriangle scale (axisRotation + rotation) i := by
  unfold PointAffine.triangle p3WheelTriangle
  split
  all_goals
    dsimp
    rw [p2_similarity_wheel_ray, p2_similarity_wheel_ray]
    have hzero : (p2Similarity scale rotation).apply wheelOrigin = wheelOrigin := by
      simp [p2Similarity, PointAffine.apply, wheelOrigin]
    rw [hzero]
    simp
    ring_nf
    trivial

theorem p3_descendant_similarity (scale rotation axisRotation : ℝ)
    (i : ℕ) (n : ℕ) (tri : Triangle)
    (hd : DescendantAt (fun x => p3Children x inverseGoldenRatio) n
      (p3WheelTriangle 1 axisRotation i) tri) :
    DescendantAt (fun x => p3Children x inverseGoldenRatio) n
      (p3WheelTriangle scale (axisRotation + rotation) i)
      ((p2Similarity scale rotation).triangle tri) := by
  have hs := PointAffine.descendant (p2Similarity scale rotation)
    (fun x => p3Children x inverseGoldenRatio)
    (fun x => PointAffine.children_p3 (p2Similarity scale rotation) x inverseGoldenRatio)
    n _ _ hd
  rw [p3_similarity_wheel_triangle] at hs
  exact hs

theorem p2_wheel_seeds_inside_transformed_outer_edge (scale rotation : ℝ)
    (hs : 0 ≤ scale) (i : ℕ) (positive : Bool) (hi : i < 5) :
    TriangleInHalfPlane (p2WheelTriangle scale rotation 0 true).a
      (p2WheelTriangle scale rotation 0 true).c
      (p2WheelTriangle scale rotation i positive) := by
  have hcanonical := p2_wheel_seeds_inside_first_outer_edge i positive hi
  have hsim := p2_similarity_triangle_in_half_plane scale rotation hs
    (wheelRay 1 0) (wheelRay 1 (Real.pi / 5))
    (p2WheelTriangle 1 0 i positive) hcanonical
  rw [p2_similarity_wheel_triangle] at hsim
  convert hsim using 1 <;> simp [p2WheelTriangle, p2_similarity_wheel_ray] <;> ring

theorem p2_wheel_second_level_has_unmatched_half_general (scale rotation : ℝ)
    (hs : 0 < scale) :
    ∃ left ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelIndices.map (fun k => p2WheelTriangle scale rotation k.1 k.2)) 2,
      ∀ right ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
        (p2WheelIndices.map (fun k => p2WheelTriangle scale rotation k.1 k.2)) 2,
        SameUnorderedSeam left right → left = right := by
  let root := p2WheelTriangle scale rotation 0 true
  let left := p2BoundaryHalf root inverseGoldenRatio
  have hroot : root ∈
      p2WheelIndices.map (fun k => p2WheelTriangle scale rotation k.1 k.2) := by
    apply List.mem_map.mpr
    exact ⟨(0, true), by decide, rfl⟩
  refine ⟨left, (mem_triangleLevels _ _ _ _).mpr ⟨root, hroot, ?_⟩, ?_⟩
  · exact (p2_wheel_boundary_half_properties scale rotation 0 true).1
  · intro right hright hs'
    obtain ⟨other, ho, hd⟩ := (mem_triangleLevels _ _ 2 right).mp hright
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
    have hb := p2_wheel_index_bound hk
    apply p2_wheel_boundary_half_partner_conditional scale rotation 0 k.1 true k.2 right
      (ne_of_gt hs) (by norm_num) hb hd hs'
    right
    exact fun j sign hj =>
      p2_wheel_seeds_inside_transformed_outer_edge scale rotation (le_of_lt hs) j sign hj

end TessellaProofs
