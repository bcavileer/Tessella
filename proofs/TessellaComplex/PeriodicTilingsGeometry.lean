module

public import TessellaComplex.Transformations
public import TessellaComplex.PeriodicCover
public import TessellaExact.PeriodicTilings

/-!
# Real-plane geometry for exact periodic tilings

This module connects exact periodic specifications to their real-plane lattice
bases and geometric tiling theorems.
-/

public section

namespace TessellaExact

open PeriodicSpec

/-- The first real lattice vector of the exact `4.6.12` specification. -/
noncomputable def truncatedTrihexagonalRealU : ℝ × ℝ :=
  truncatedTrihexagonalSpec.latticeU.toPlane

/-- The second real lattice vector of the exact `4.6.12` specification. -/
noncomputable def truncatedTrihexagonalRealV : ℝ × ℝ :=
  truncatedTrihexagonalSpec.latticeV.toPlane

theorem truncatedTrihexagonalRealU_eq :
    truncatedTrihexagonalRealU =
      (6 + 6 * Real.sqrt 3, 6 + 2 * Real.sqrt 3) := by
  simp [truncatedTrihexagonalRealU, truncatedTrihexagonalSpec,
    p3, q3, PointQ.toPlane, QuadraticInt.toReal]

theorem truncatedTrihexagonalRealV_eq :
    truncatedTrihexagonalRealV =
      (0, 12 + 4 * Real.sqrt 3) := by
  simp [truncatedTrihexagonalRealV, truncatedTrihexagonalSpec,
    p3, q3, PointQ.toPlane, QuadraticInt.toReal]

/-- The exact `4.6.12` lattice basis is non-degenerate after real embedding. -/
theorem truncatedTrihexagonalRealBasis_nondegenerate :
    parallelogramDet truncatedTrihexagonalRealU
      truncatedTrihexagonalRealV ≠ 0 := by
  rw [truncatedTrihexagonalRealU_eq, truncatedTrihexagonalRealV_eq]
  simp only [parallelogramDet]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hu : 0 < 6 + 6 * Real.sqrt 3 := by positivity
  have hv : 0 < 12 + 4 * Real.sqrt 3 := by positivity
  simpa using ne_of_gt (mul_pos hu hv)

/-- The exact `4.6.12` basis is positively oriented after real embedding. -/
theorem truncatedTrihexagonalRealBasis_det_pos :
    0 < parallelogramDet truncatedTrihexagonalRealU
      truncatedTrihexagonalRealV := by
  rw [truncatedTrihexagonalRealU_eq, truncatedTrihexagonalRealV_eq]
  simp only [parallelogramDet]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hu : 0 < 6 + 6 * Real.sqrt 3 := by positivity
  have hv : 0 < 12 + 4 * Real.sqrt 3 := by positivity
  nlinarith

/-- Positively oriented determinant in the exact specification's embedding. -/
theorem truncatedTrihexagonalExactBasis_det_pos :
    0 < parallelogramDet truncatedTrihexagonalSpec.latticeU.toPlane
      truncatedTrihexagonalSpec.latticeV.toPlane := by
  change 0 < parallelogramDet truncatedTrihexagonalRealU
    truncatedTrihexagonalRealV
  exact truncatedTrihexagonalRealBasis_det_pos

/-- The half-plane regions associated with the six exact `4.6.12` tiles. -/
noncomputable def truncatedTrihexagonalRealTiles :
    Fin truncatedTrihexagonalSpec.cellTiles.size → Set (ℝ × ℝ) :=
  fun tile => truncatedTrihexagonalSpec.tileRegion tile.val

/-- The closed fundamental parallelograms of the exact `4.6.12` lattice cover
the plane and have pairwise-disjoint interiors. -/
theorem truncatedTrihexagonal_latticeCell_tiles_plane :
    CoversSpace (fun ij : ℤ × ℤ =>
      translateRegion
        (latticeShift truncatedTrihexagonalRealU truncatedTrihexagonalRealV ij)
        (latticeParallelogram truncatedTrihexagonalRealU
          truncatedTrihexagonalRealV truncatedTrihexagonalRealBasis_nondegenerate)) ∧
      (∀ ij kl : ℤ × ℤ, ij ≠ kl →
        Disjoint
          (interior (translateRegion
            (latticeShift truncatedTrihexagonalRealU truncatedTrihexagonalRealV ij)
            (latticeParallelogram truncatedTrihexagonalRealU
              truncatedTrihexagonalRealV truncatedTrihexagonalRealBasis_nondegenerate)))
          (interior (translateRegion
            (latticeShift truncatedTrihexagonalRealU truncatedTrihexagonalRealV kl)
            (latticeParallelogram truncatedTrihexagonalRealU
              truncatedTrihexagonalRealV truncatedTrihexagonalRealBasis_nondegenerate)))) :=
  latticeParallelogram_translates_tile_plane truncatedTrihexagonalRealU
    truncatedTrihexagonalRealV truncatedTrihexagonalRealBasis_nondegenerate

/-- The six certified `4.6.12` half-plane regions and all their lattice
translates cover the plane with pairwise-disjoint interiors. -/
theorem truncatedTrihexagonal_tiles_plane :
    CoversSpace
      (fundamentalCellCopies truncatedTrihexagonalRealU
        truncatedTrihexagonalRealV truncatedTrihexagonalRealTiles) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies truncatedTrihexagonalRealU
          truncatedTrihexagonalRealV truncatedTrihexagonalRealTiles) := by
  have htiling := truncatedTrihexagonalSpec.tiles_plane_of_checks
    (by norm_num) truncatedTrihexagonalCover
    (p3 (-4) (-4) 10 2) (p3 4 6 4 2)
    (p3 2 0 (-2) 0) (p3 (-2) (-4) 10 4)
    truncatedTrihexagonal_cell_cover_check
    truncatedTrihexagonal_window_separated_check
    truncatedTrihexagonal_strip_bounded_check
  change CoversSpace
      (fundamentalCellCopies truncatedTrihexagonalSpec.latticeU.toPlane
        truncatedTrihexagonalSpec.latticeV.toPlane
        (fun tile : Fin truncatedTrihexagonalSpec.cellTiles.size =>
          truncatedTrihexagonalSpec.tileRegion tile.val)) ∧
    InteriorsPairwiseDisjointIn
      (fundamentalCellCopies truncatedTrihexagonalSpec.latticeU.toPlane
        truncatedTrihexagonalSpec.latticeV.toPlane
        (fun tile : Fin truncatedTrihexagonalSpec.cellTiles.size =>
          truncatedTrihexagonalSpec.tileRegion tile.val))
  exact htiling

/-- Each half-plane `4.6.12` tile region is exactly the convex hull of its
exact vertex list, so the whole-plane theorem is about the vertex polygons. -/
theorem truncatedTrihexagonalRealTiles_eq_convexHull
    (tile : Fin truncatedTrihexagonalSpec.cellTiles.size) :
    truncatedTrihexagonalRealTiles tile =
      convexHull ℝ (truncatedTrihexagonalSpec.tileVertexSet tile.val) :=
  truncatedTrihexagonalSpec.tileRegion_eq_convexHull tile.val
    truncatedTrihexagonal_convex_ccw_check tile.isLt (by norm_num)

/-- The convex hulls of the exact `4.6.12` vertex lists and all their lattice
translates cover the plane with pairwise-disjoint interiors. -/
theorem truncatedTrihexagonal_polygons_tile_plane :
    CoversSpace
      (fundamentalCellCopies truncatedTrihexagonalRealU
        truncatedTrihexagonalRealV
        (fun tile : Fin truncatedTrihexagonalSpec.cellTiles.size =>
          convexHull ℝ (truncatedTrihexagonalSpec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies truncatedTrihexagonalRealU
          truncatedTrihexagonalRealV
          (fun tile : Fin truncatedTrihexagonalSpec.cellTiles.size =>
            convexHull ℝ (truncatedTrihexagonalSpec.tileVertexSet tile.val))) :=
  truncatedTrihexagonalSpec.polygons_tile_plane_of_checks
    (by norm_num) truncatedTrihexagonalCover
    (p3 (-4) (-4) 10 2) (p3 4 6 4 2)
    (p3 2 0 (-2) 0) (p3 (-2) (-4) 10 4)
    truncatedTrihexagonal_cell_cover_check
    truncatedTrihexagonal_window_separated_check
    truncatedTrihexagonal_strip_bounded_check
    truncatedTrihexagonal_convex_ccw_check

end TessellaExact
