module

public import TessellaComplex.QuadraticInt
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Transforming periodic edge matching

Mapping both endpoints of each edge preserves the existing distinct-index
partner relation. This alone does not establish coverage or non-overlap; an
arbitrary map can even collapse edges.
-/

public section

namespace TessellaExact.PeriodicSpec

/-- The distinct-index reversed-edge property after embedding and mapping all
vertices of a periodic specification. -/
def MappedInfiniteEdgeMatched {d : Int} (spec : PeriodicSpec d) (scale : ℝ)
    (f : ℂ → ℂ) : Prop :=
    ∀ (i j : Int) (t : Nat), t < spec.cellTiles.size →
      ∀ (e : Nat), e < spec.cellTiles[t]!.vertices.size →
        ∃ (i' j' : Int) (t' e' : Nat),
          t' < spec.cellTiles.size ∧
          e' < spec.cellTiles[t']!.vertices.size ∧
          (i' ≠ i ∨ j' ≠ j ∨ t' ≠ t) ∧
          f (PointQ.toComplex scale (spec.tileAt i' j' t').vertices[e']!) =
            f (PointQ.toComplex scale
              (spec.tileAt i j t).vertices[(e + 1) % spec.cellTiles[t]!.vertices.size]!) ∧
          f (PointQ.toComplex scale
              (spec.tileAt i' j' t').vertices[(e' + 1) % spec.cellTiles[t']!.vertices.size]!) =
            f (PointQ.toComplex scale (spec.tileAt i j t).vertices[e]!)

/-- Every reversed edge partner remains a partner after the same point map is
applied to the complex embedding of every vertex. -/
theorem mapped_infinite_edge_partners {d : Int} (spec : PeriodicSpec d)
    (hmatch : spec.InfiniteEdgeMatched) (scale : ℝ) (f : ℂ → ℂ) :
    spec.MappedInfiniteEdgeMatched scale f := by
  intro i j t ht e he
  obtain ⟨i', j', t', e', ht', he', hdistinct, hfirst, hsecond⟩ :=
    hmatch i j t ht e he
  exact ⟨i', j', t', e', ht', he', hdistinct,
    congrArg (f ∘ PointQ.toComplex scale) hfirst,
    congrArg (f ∘ PointQ.toComplex scale) hsecond⟩

/-- An isometry preserves squared edge lengths, including under reflection. -/
theorem isometry_normSq_sub (f : ℂ → ℂ) (hf : Isometry f) (a b : ℂ) :
    Complex.normSq (f a - f b) = Complex.normSq (a - b) := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rw [← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]

/-- Isometries preserve the dot product of two edges sharing a vertex. -/
theorem isometry_edge_dot (f : ℂ → ℂ) (hf : Isometry f) (a b c : ℂ) :
    (f a - f b).re * (f c - f b).re + (f a - f b).im * (f c - f b).im =
      (a - b).re * (c - b).re + (a - b).im * (c - b).im := by
  have hab := isometry_normSq_sub f hf a b
  have hcb := isometry_normSq_sub f hf c b
  have hac := isometry_normSq_sub f hf a c
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at *
  nlinarith

/-- A regular exact tile keeps its edge lengths and interior dot products
after embedding and applying any isometry. -/
theorem isometry_tile_regular {d : Int} (hd : 0 ≤ d) (spec : PeriodicSpec d)
    (tile : PeriodicTile d) (scale : ℝ) (hreg : spec.tileIsRegular tile = true)
    (f : ℂ → ℂ) (hf : Isometry f) :
    ∃ expectedDot, spec.expectedInteriorDot tile.sides = some expectedDot ∧
      0 < tile.sides ∧ tile.vertices.size = tile.sides ∧
      ∀ i, i < tile.vertices.size →
        let cur := f (PointQ.toComplex scale tile.vertices[i]!)
        let nxt := f (PointQ.toComplex scale tile.vertices[(i + 1) % tile.vertices.size]!)
        let prv := f (PointQ.toComplex scale
          tile.vertices[(i + tile.vertices.size - 1) % tile.vertices.size]!)
        Complex.normSq (nxt - cur) = scale ^ 2 * spec.edgeLengthSq.toReal ∧
        (prv - cur).re * (nxt - cur).re + (prv - cur).im * (nxt - cur).im =
          scale ^ 2 * expectedDot.toReal := by
  obtain ⟨dot, hdot, hpos, hsize, hall⟩ := tileIsRegular_toComplex hd spec tile scale hreg
  refine ⟨dot, hdot, hpos, hsize, ?_⟩
  intro i hi
  obtain ⟨hlen, hangle⟩ := hall i hi
  constructor
  · rw [isometry_normSq_sub f hf]
    exact hlen
  · rw [isometry_edge_dot f hf]
    exact hangle

/-- A real affine map, expressed in complex coordinates. -/
noncomputable def affineMap (a b c d : ℝ) (offset z : ℂ) : ℂ :=
  ⟨a * z.re + b * z.im + offset.re, c * z.re + d * z.im + offset.im⟩

/-- Invertibility prevents an affine map from collapsing distinct vertices. -/
theorem affineMap_injective (a b c d : ℝ) (offset : ℂ)
    (hdet : a * d - b * c ≠ 0) : Function.Injective (affineMap a b c d offset) := by
  intro z w h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [affineMap] at hr hi
  have hx : (a * d - b * c) * (z.re - w.re) = 0 := by
    linear_combination d * hr - b * hi
  have hy : (a * d - b * c) * (z.im - w.im) = 0 := by
    linear_combination a * hi - c * hr
  apply Complex.ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet)

/-- The oriented double area of a triangle scales by the determinant. -/
theorem affineMap_signed_area (a b c d : ℝ) (offset p q r : ℂ) :
    let f := affineMap a b c d offset
    (f q - f p).re * (f r - f p).im - (f q - f p).im * (f r - f p).re =
      (a * d - b * c) *
        ((q - p).re * (r - p).im - (q - p).im * (r - p).re) := by
  simp only [affineMap, Complex.sub_re, Complex.sub_im]
  ring

/-- Map the unit equilateral triangle to the triangle with the specified base
and apex. The map is invertible when the base and apex height are nonzero. -/
noncomputable def triangleMap (base apexX apexY : ℝ) : ℂ → ℂ :=
  affineMap base ((2 * apexX - base) / √3) 0 (2 * apexY / √3) 0

theorem triangleMap_vertices (base apexX apexY : ℝ) :
    triangleMap base apexX apexY 0 = 0 ∧
    triangleMap base apexX apexY 1 = ⟨base, 0⟩ ∧
    triangleMap base apexX apexY ⟨1 / 2, √3 / 2⟩ = ⟨apexX, apexY⟩ := by
  have hs : √(3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp only [triangleMap, affineMap, Complex.zero_re, Complex.zero_im,
    Complex.one_re, Complex.one_im, mul_zero, zero_mul, add_zero, zero_add]
  constructor
  · rfl
  constructor
  · simp
  · apply Complex.ext <;> simp only
    · field_simp
      ring
    · field_simp

theorem triangleMap_injective (base apexX apexY : ℝ)
    (hbase : base ≠ 0) (hheight : apexY ≠ 0) :
    Function.Injective (triangleMap base apexX apexY) := by
  apply affineMap_injective
  have hs : √(3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp only [mul_zero, sub_zero]
  exact mul_ne_zero hbase (div_ne_zero (mul_ne_zero (by norm_num) hheight) hs)

end TessellaExact.PeriodicSpec
