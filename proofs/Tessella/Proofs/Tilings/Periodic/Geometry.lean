module

public import Tessella.Proofs.Core.Geometry.Transformations
public import Tessella.Proofs.Tilings.Periodic.Cover
public import Tessella.Exact.Tilings.Periodic.Certificates.Cover

/-!
# Real-plane geometry for exact periodic tilings

This module connects exact periodic specifications to their real-plane lattice
bases and geometric tiling theorems.
-/

public section

namespace Tessella.Exact

open PeriodicSpec

/-- The first real lattice vector of the exact {lit}`4.6.12` specification. -/
noncomputable def truncatedTrihexagonalRealU : ℝ × ℝ :=
  truncatedTrihexagonalSpec.latticeU.toPlane

/-- The second real lattice vector of the exact {lit}`4.6.12` specification. -/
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

/-- The exact {lit}`4.6.12` lattice basis is non-degenerate after real embedding. -/
theorem truncatedTrihexagonalRealBasis_nondegenerate :
    parallelogramDet truncatedTrihexagonalRealU
      truncatedTrihexagonalRealV ≠ 0 := by
  rw [truncatedTrihexagonalRealU_eq, truncatedTrihexagonalRealV_eq]
  simp only [parallelogramDet]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hu : 0 < 6 + 6 * Real.sqrt 3 := by positivity
  have hv : 0 < 12 + 4 * Real.sqrt 3 := by positivity
  simpa using ne_of_gt (mul_pos hu hv)

/-- The exact {lit}`4.6.12` basis is positively oriented after real embedding. -/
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

/-- The half-plane regions associated with the six exact {lit}`4.6.12` tiles. -/
noncomputable def truncatedTrihexagonalRealTiles :
    Fin truncatedTrihexagonalSpec.cellTiles.size → Set (ℝ × ℝ) :=
  fun tile => truncatedTrihexagonalSpec.tileRegion tile.val

/-- The closed fundamental parallelograms of the exact {lit}`4.6.12` lattice cover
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

/-- The six certified {lit}`4.6.12` half-plane regions and all their lattice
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

/-- Each half-plane {lit}`4.6.12` tile region is exactly the convex hull of its
exact vertex list, so the whole-plane theorem is about the vertex polygons. -/
theorem truncatedTrihexagonalRealTiles_eq_convexHull
    (tile : Fin truncatedTrihexagonalSpec.cellTiles.size) :
    truncatedTrihexagonalRealTiles tile =
      convexHull ℝ (truncatedTrihexagonalSpec.tileVertexSet tile.val) :=
  truncatedTrihexagonalSpec.tileRegion_eq_convexHull tile.val
    truncatedTrihexagonal_convex_ccw_check tile.isLt (by norm_num)

/-- The convex hulls of the exact {lit}`4.6.12` vertex lists and all their lattice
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

/-! ## Remaining fixed periodic specifications -/

theorem square_tiles_plane :
    CoversSpace
        (fundamentalCellCopies squareSpec.latticeU.toPlane
          squareSpec.latticeV.toPlane
          (fun tile : Fin squareSpec.cellTiles.size =>
            squareSpec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies squareSpec.latticeU.toPlane
          squareSpec.latticeV.toPlane
          (fun tile : Fin squareSpec.cellTiles.size =>
            squareSpec.tileRegion tile.val)) :=
  squareSpec.tiles_plane_of_checks
    (by norm_num) squareCover
    (p2 0 0 0 0) (p2 1 0 0 0) (p2 0 0 0 0) (p2 1 0 1 0)
    square_cell_cover_check
    square_window_separated_check
    square_strip_bounded_check

theorem square_tileRegion_eq_convexHull
    (tile : Fin squareSpec.cellTiles.size) :
    squareSpec.tileRegion tile.val = convexHull ℝ (squareSpec.tileVertexSet tile.val) :=
  squareSpec.tileRegion_eq_convexHull tile.val
    square_convex_ccw_check tile.isLt (by norm_num)

theorem square_polygons_tile_plane :
    CoversSpace
        (fundamentalCellCopies squareSpec.latticeU.toPlane
          squareSpec.latticeV.toPlane
          (fun tile : Fin squareSpec.cellTiles.size =>
            convexHull ℝ (squareSpec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies squareSpec.latticeU.toPlane
          squareSpec.latticeV.toPlane
          (fun tile : Fin squareSpec.cellTiles.size =>
            convexHull ℝ (squareSpec.tileVertexSet tile.val))) :=
  squareSpec.polygons_tile_plane_of_checks
    (by norm_num) squareCover
    (p2 0 0 0 0) (p2 1 0 0 0) (p2 0 0 0 0) (p2 1 0 1 0)
    square_cell_cover_check
    square_window_separated_check
    square_strip_bounded_check
    square_convex_ccw_check

theorem truncatedSquare_tiles_plane :
    CoversSpace
        (fundamentalCellCopies truncatedSquareSpec.latticeU.toPlane
          truncatedSquareSpec.latticeV.toPlane
          (fun tile : Fin truncatedSquareSpec.cellTiles.size =>
            truncatedSquareSpec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies truncatedSquareSpec.latticeU.toPlane
          truncatedSquareSpec.latticeV.toPlane
          (fun tile : Fin truncatedSquareSpec.cellTiles.size =>
            truncatedSquareSpec.tileRegion tile.val)) :=
  truncatedSquareSpec.tiles_plane_of_checks
    (by norm_num) truncatedSquareCover
    (p2 (-1) 0 0 0) (p2 2 1 1 0) (p2 0 0 (-1) 0) (p2 1 1 2 1)
    truncatedSquare_cell_cover_check
    truncatedSquare_window_separated_check
    truncatedSquare_strip_bounded_check

theorem truncatedSquare_tileRegion_eq_convexHull
    (tile : Fin truncatedSquareSpec.cellTiles.size) :
    truncatedSquareSpec.tileRegion tile.val = convexHull ℝ (truncatedSquareSpec.tileVertexSet tile.val) :=
  truncatedSquareSpec.tileRegion_eq_convexHull tile.val
    truncatedSquare_convex_ccw_check tile.isLt (by norm_num)

theorem truncatedSquare_polygons_tile_plane :
    CoversSpace
        (fundamentalCellCopies truncatedSquareSpec.latticeU.toPlane
          truncatedSquareSpec.latticeV.toPlane
          (fun tile : Fin truncatedSquareSpec.cellTiles.size =>
            convexHull ℝ (truncatedSquareSpec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies truncatedSquareSpec.latticeU.toPlane
          truncatedSquareSpec.latticeV.toPlane
          (fun tile : Fin truncatedSquareSpec.cellTiles.size =>
            convexHull ℝ (truncatedSquareSpec.tileVertexSet tile.val))) :=
  truncatedSquareSpec.polygons_tile_plane_of_checks
    (by norm_num) truncatedSquareCover
    (p2 (-1) 0 0 0) (p2 2 1 1 0) (p2 0 0 (-1) 0) (p2 1 1 2 1)
    truncatedSquare_cell_cover_check
    truncatedSquare_window_separated_check
    truncatedSquare_strip_bounded_check
    truncatedSquare_convex_ccw_check

theorem triangular_tiles_plane :
    CoversSpace
        (fundamentalCellCopies triangularSpec.latticeU.toPlane
          triangularSpec.latticeV.toPlane
          (fun tile : Fin triangularSpec.cellTiles.size =>
            triangularSpec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies triangularSpec.latticeU.toPlane
          triangularSpec.latticeV.toPlane
          (fun tile : Fin triangularSpec.cellTiles.size =>
            triangularSpec.tileRegion tile.val)) :=
  triangularSpec.tiles_plane_of_checks
    (by norm_num) triangularCover
    (p3 0 0 0 0) (p3 2 0 0 0) (p3 0 0 0 0) (p3 1 0 0 1)
    triangular_cell_cover_check
    triangular_window_separated_check
    triangular_strip_bounded_check

theorem triangular_tileRegion_eq_convexHull
    (tile : Fin triangularSpec.cellTiles.size) :
    triangularSpec.tileRegion tile.val = convexHull ℝ (triangularSpec.tileVertexSet tile.val) :=
  triangularSpec.tileRegion_eq_convexHull tile.val
    triangular_convex_ccw_check tile.isLt (by norm_num)

theorem triangular_polygons_tile_plane :
    CoversSpace
        (fundamentalCellCopies triangularSpec.latticeU.toPlane
          triangularSpec.latticeV.toPlane
          (fun tile : Fin triangularSpec.cellTiles.size =>
            convexHull ℝ (triangularSpec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies triangularSpec.latticeU.toPlane
          triangularSpec.latticeV.toPlane
          (fun tile : Fin triangularSpec.cellTiles.size =>
            convexHull ℝ (triangularSpec.tileVertexSet tile.val))) :=
  triangularSpec.polygons_tile_plane_of_checks
    (by norm_num) triangularCover
    (p3 0 0 0 0) (p3 2 0 0 0) (p3 0 0 0 0) (p3 1 0 0 1)
    triangular_cell_cover_check
    triangular_window_separated_check
    triangular_strip_bounded_check
    triangular_convex_ccw_check

theorem hexagonal_tiles_plane :
    CoversSpace
        (fundamentalCellCopies hexagonalSpec.latticeU.toPlane
          hexagonalSpec.latticeV.toPlane
          (fun tile : Fin hexagonalSpec.cellTiles.size =>
            hexagonalSpec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies hexagonalSpec.latticeU.toPlane
          hexagonalSpec.latticeV.toPlane
          (fun tile : Fin hexagonalSpec.cellTiles.size =>
            hexagonalSpec.tileRegion tile.val)) :=
  hexagonalSpec.tiles_plane_of_swapped_checks
    (by norm_num) hexagonalCover
    (p3 (-1) 0 0 1) (p3 1 0 0 (-1)) (p3 (-1) 0 0 (-1)) (p3 1 0 0 1)
    hexagonal_cell_cover_check
    hexagonal_window_separated_check
    hexagonal_strip_bounded_check

theorem hexagonal_tileRegion_eq_convexHull
    (tile : Fin hexagonalSpec.cellTiles.size) :
    hexagonalSpec.tileRegion tile.val = convexHull ℝ (hexagonalSpec.tileVertexSet tile.val) :=
  hexagonalSpec.tileRegion_eq_convexHull tile.val
    hexagonal_convex_ccw_check tile.isLt (by norm_num)

theorem hexagonal_polygons_tile_plane :
    CoversSpace
        (fundamentalCellCopies hexagonalSpec.latticeU.toPlane
          hexagonalSpec.latticeV.toPlane
          (fun tile : Fin hexagonalSpec.cellTiles.size =>
            convexHull ℝ (hexagonalSpec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies hexagonalSpec.latticeU.toPlane
          hexagonalSpec.latticeV.toPlane
          (fun tile : Fin hexagonalSpec.cellTiles.size =>
            convexHull ℝ (hexagonalSpec.tileVertexSet tile.val))) :=
  hexagonalSpec.polygons_tile_plane_of_swapped_checks
    (by norm_num) hexagonalCover
    (p3 (-1) 0 0 1) (p3 1 0 0 (-1)) (p3 (-1) 0 0 (-1)) (p3 1 0 0 1)
    hexagonal_cell_cover_check
    hexagonal_window_separated_check
    hexagonal_strip_bounded_check
    hexagonal_convex_ccw_check

theorem trihexagonal_tiles_plane :
    CoversSpace
        (fundamentalCellCopies trihexagonalSpec.latticeU.toPlane
          trihexagonalSpec.latticeV.toPlane
          (fun tile : Fin trihexagonalSpec.cellTiles.size =>
            trihexagonalSpec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies trihexagonalSpec.latticeU.toPlane
          trihexagonalSpec.latticeV.toPlane
          (fun tile : Fin trihexagonalSpec.cellTiles.size =>
            trihexagonalSpec.tileRegion tile.val)) :=
  trihexagonalSpec.tiles_plane_of_checks
    (by norm_num) trihexagonalCover
    (p3 (-1) 0 0 1) (p3 3 0 0 (-1)) (p3 (-1) 0 0 (-1)) (p3 1 0 0 1)
    trihexagonal_cell_cover_check
    trihexagonal_window_separated_check
    trihexagonal_strip_bounded_check

theorem trihexagonal_tileRegion_eq_convexHull
    (tile : Fin trihexagonalSpec.cellTiles.size) :
    trihexagonalSpec.tileRegion tile.val = convexHull ℝ (trihexagonalSpec.tileVertexSet tile.val) :=
  trihexagonalSpec.tileRegion_eq_convexHull tile.val
    trihexagonal_convex_ccw_check tile.isLt (by norm_num)

theorem trihexagonal_polygons_tile_plane :
    CoversSpace
        (fundamentalCellCopies trihexagonalSpec.latticeU.toPlane
          trihexagonalSpec.latticeV.toPlane
          (fun tile : Fin trihexagonalSpec.cellTiles.size =>
            convexHull ℝ (trihexagonalSpec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies trihexagonalSpec.latticeU.toPlane
          trihexagonalSpec.latticeV.toPlane
          (fun tile : Fin trihexagonalSpec.cellTiles.size =>
            convexHull ℝ (trihexagonalSpec.tileVertexSet tile.val))) :=
  trihexagonalSpec.polygons_tile_plane_of_checks
    (by norm_num) trihexagonalCover
    (p3 (-1) 0 0 1) (p3 3 0 0 (-1)) (p3 (-1) 0 0 (-1)) (p3 1 0 0 1)
    trihexagonal_cell_cover_check
    trihexagonal_window_separated_check
    trihexagonal_strip_bounded_check
    trihexagonal_convex_ccw_check

theorem elongatedTriangular_tiles_plane :
    CoversSpace
        (fundamentalCellCopies elongatedTriangularSpec.latticeU.toPlane
          elongatedTriangularSpec.latticeV.toPlane
          (fun tile : Fin elongatedTriangularSpec.cellTiles.size =>
            elongatedTriangularSpec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies elongatedTriangularSpec.latticeU.toPlane
          elongatedTriangularSpec.latticeV.toPlane
          (fun tile : Fin elongatedTriangularSpec.cellTiles.size =>
            elongatedTriangularSpec.tileRegion tile.val)) :=
  elongatedTriangularSpec.tiles_plane_of_checks
    (by norm_num) elongatedTriangularCover
    (p3 0 0 2 0) (p3 2 0 0 0) (p3 0 0 0 0) (p3 1 0 2 1)
    elongatedTriangular_cell_cover_check
    elongatedTriangular_window_separated_check
    elongatedTriangular_strip_bounded_check

theorem elongatedTriangular_tileRegion_eq_convexHull
    (tile : Fin elongatedTriangularSpec.cellTiles.size) :
    elongatedTriangularSpec.tileRegion tile.val = convexHull ℝ (elongatedTriangularSpec.tileVertexSet tile.val) :=
  elongatedTriangularSpec.tileRegion_eq_convexHull tile.val
    elongatedTriangular_convex_ccw_check tile.isLt (by norm_num)

theorem elongatedTriangular_polygons_tile_plane :
    CoversSpace
        (fundamentalCellCopies elongatedTriangularSpec.latticeU.toPlane
          elongatedTriangularSpec.latticeV.toPlane
          (fun tile : Fin elongatedTriangularSpec.cellTiles.size =>
            convexHull ℝ (elongatedTriangularSpec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies elongatedTriangularSpec.latticeU.toPlane
          elongatedTriangularSpec.latticeV.toPlane
          (fun tile : Fin elongatedTriangularSpec.cellTiles.size =>
            convexHull ℝ (elongatedTriangularSpec.tileVertexSet tile.val))) :=
  elongatedTriangularSpec.polygons_tile_plane_of_checks
    (by norm_num) elongatedTriangularCover
    (p3 0 0 2 0) (p3 2 0 0 0) (p3 0 0 0 0) (p3 1 0 2 1)
    elongatedTriangular_cell_cover_check
    elongatedTriangular_window_separated_check
    elongatedTriangular_strip_bounded_check
    elongatedTriangular_convex_ccw_check

theorem truncatedHexagonal_tiles_plane :
    CoversSpace
        (fundamentalCellCopies truncatedHexagonalSpec.latticeU.toPlane
          truncatedHexagonalSpec.latticeV.toPlane
          (fun tile : Fin truncatedHexagonalSpec.cellTiles.size =>
            truncatedHexagonalSpec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies truncatedHexagonalSpec.latticeU.toPlane
          truncatedHexagonalSpec.latticeV.toPlane
          (fun tile : Fin truncatedHexagonalSpec.cellTiles.size =>
            truncatedHexagonalSpec.tileRegion tile.val)) :=
  truncatedHexagonalSpec.tiles_plane_of_checks
    (by norm_num) truncatedHexagonalCover
    (p3 (-1) (-1) 1 1) (p3 3 1 (-1) (-1)) (p3 (-1) 0 (-2) (-1)) (p3 1 0 2 1)
    truncatedHexagonal_cell_cover_check
    truncatedHexagonal_window_separated_check
    truncatedHexagonal_strip_bounded_check

theorem truncatedHexagonal_tileRegion_eq_convexHull
    (tile : Fin truncatedHexagonalSpec.cellTiles.size) :
    truncatedHexagonalSpec.tileRegion tile.val = convexHull ℝ (truncatedHexagonalSpec.tileVertexSet tile.val) :=
  truncatedHexagonalSpec.tileRegion_eq_convexHull tile.val
    truncatedHexagonal_convex_ccw_check tile.isLt (by norm_num)

theorem truncatedHexagonal_polygons_tile_plane :
    CoversSpace
        (fundamentalCellCopies truncatedHexagonalSpec.latticeU.toPlane
          truncatedHexagonalSpec.latticeV.toPlane
          (fun tile : Fin truncatedHexagonalSpec.cellTiles.size =>
            convexHull ℝ (truncatedHexagonalSpec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies truncatedHexagonalSpec.latticeU.toPlane
          truncatedHexagonalSpec.latticeV.toPlane
          (fun tile : Fin truncatedHexagonalSpec.cellTiles.size =>
            convexHull ℝ (truncatedHexagonalSpec.tileVertexSet tile.val))) :=
  truncatedHexagonalSpec.polygons_tile_plane_of_checks
    (by norm_num) truncatedHexagonalCover
    (p3 (-1) (-1) 1 1) (p3 3 1 (-1) (-1)) (p3 (-1) 0 (-2) (-1)) (p3 1 0 2 1)
    truncatedHexagonal_cell_cover_check
    truncatedHexagonal_window_separated_check
    truncatedHexagonal_strip_bounded_check
    truncatedHexagonal_convex_ccw_check

theorem snubSquare_tiles_plane :
    CoversSpace
        (fundamentalCellCopies snubSquareSpec.latticeU.toPlane
          snubSquareSpec.latticeV.toPlane
          (fun tile : Fin snubSquareSpec.cellTiles.size =>
            snubSquareSpec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies snubSquareSpec.latticeU.toPlane
          snubSquareSpec.latticeV.toPlane
          (fun tile : Fin snubSquareSpec.cellTiles.size =>
            snubSquareSpec.tileRegion tile.val)) :=
  snubSquareSpec.tiles_plane_of_checks
    (by norm_num) snubSquareCover
    (p3 0 (-1) 1 0) (p3 3 1 1 1) (p3 1 0 0 (-1)) (p3 3 0 2 1)
    snubSquare_cell_cover_check
    snubSquare_window_separated_check
    snubSquare_strip_bounded_check

theorem snubSquare_tileRegion_eq_convexHull
    (tile : Fin snubSquareSpec.cellTiles.size) :
    snubSquareSpec.tileRegion tile.val = convexHull ℝ (snubSquareSpec.tileVertexSet tile.val) :=
  snubSquareSpec.tileRegion_eq_convexHull tile.val
    snubSquare_convex_ccw_check tile.isLt (by norm_num)

theorem snubSquare_polygons_tile_plane :
    CoversSpace
        (fundamentalCellCopies snubSquareSpec.latticeU.toPlane
          snubSquareSpec.latticeV.toPlane
          (fun tile : Fin snubSquareSpec.cellTiles.size =>
            convexHull ℝ (snubSquareSpec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies snubSquareSpec.latticeU.toPlane
          snubSquareSpec.latticeV.toPlane
          (fun tile : Fin snubSquareSpec.cellTiles.size =>
            convexHull ℝ (snubSquareSpec.tileVertexSet tile.val))) :=
  snubSquareSpec.polygons_tile_plane_of_checks
    (by norm_num) snubSquareCover
    (p3 0 (-1) 1 0) (p3 3 1 1 1) (p3 1 0 0 (-1)) (p3 3 0 2 1)
    snubSquare_cell_cover_check
    snubSquare_window_separated_check
    snubSquare_strip_bounded_check
    snubSquare_convex_ccw_check

theorem snubHexagonal_tiles_plane :
    CoversSpace
        (fundamentalCellCopies snubHexagonalSpec.latticeU.toPlane
          snubHexagonalSpec.latticeV.toPlane
          (fun tile : Fin snubHexagonalSpec.cellTiles.size =>
            snubHexagonalSpec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies snubHexagonalSpec.latticeU.toPlane
          snubHexagonalSpec.latticeV.toPlane
          (fun tile : Fin snubHexagonalSpec.cellTiles.size =>
            snubHexagonalSpec.tileRegion tile.val)) :=
  snubHexagonalSpec.tiles_plane_of_checks
    (by norm_num) snubHexagonalCover
    (p3 0 0 0 2) (p3 3 0 0 (-1)) (p3 (-1) 0 0 (-1)) (p3 2 0 0 2)
    snubHexagonal_cell_cover_check
    snubHexagonal_window_separated_check
    snubHexagonal_strip_bounded_check

theorem snubHexagonal_tileRegion_eq_convexHull
    (tile : Fin snubHexagonalSpec.cellTiles.size) :
    snubHexagonalSpec.tileRegion tile.val = convexHull ℝ (snubHexagonalSpec.tileVertexSet tile.val) :=
  snubHexagonalSpec.tileRegion_eq_convexHull tile.val
    snubHexagonal_convex_ccw_check tile.isLt (by norm_num)

theorem snubHexagonal_polygons_tile_plane :
    CoversSpace
        (fundamentalCellCopies snubHexagonalSpec.latticeU.toPlane
          snubHexagonalSpec.latticeV.toPlane
          (fun tile : Fin snubHexagonalSpec.cellTiles.size =>
            convexHull ℝ (snubHexagonalSpec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies snubHexagonalSpec.latticeU.toPlane
          snubHexagonalSpec.latticeV.toPlane
          (fun tile : Fin snubHexagonalSpec.cellTiles.size =>
            convexHull ℝ (snubHexagonalSpec.tileVertexSet tile.val))) :=
  snubHexagonalSpec.polygons_tile_plane_of_checks
    (by norm_num) snubHexagonalCover
    (p3 0 0 0 2) (p3 3 0 0 (-1)) (p3 (-1) 0 0 (-1)) (p3 2 0 0 2)
    snubHexagonal_cell_cover_check
    snubHexagonal_window_separated_check
    snubHexagonal_strip_bounded_check
    snubHexagonal_convex_ccw_check

theorem rhombitrihexagonal_tiles_plane :
    CoversSpace
        (fundamentalCellCopies rhombitrihexagonalSpec.latticeU.toPlane
          rhombitrihexagonalSpec.latticeV.toPlane
          (fun tile : Fin rhombitrihexagonalSpec.cellTiles.size =>
            rhombitrihexagonalSpec.tileRegion tile.val)) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies rhombitrihexagonalSpec.latticeU.toPlane
          rhombitrihexagonalSpec.latticeV.toPlane
          (fun tile : Fin rhombitrihexagonalSpec.cellTiles.size =>
            rhombitrihexagonalSpec.tileRegion tile.val)) :=
  rhombitrihexagonalSpec.tiles_plane_of_checks
    (by norm_num) rhombitrihexagonalCover
    (p3 (-1) 0 (-2) (-1)) (p3 1 1 1 1) (p3 1 0 (-2) (-1)) (p3 (-1) (-1) 1 1)
    rhombitrihexagonal_cell_cover_check
    rhombitrihexagonal_window_separated_check
    rhombitrihexagonal_strip_bounded_check

theorem rhombitrihexagonal_tileRegion_eq_convexHull
    (tile : Fin rhombitrihexagonalSpec.cellTiles.size) :
    rhombitrihexagonalSpec.tileRegion tile.val = convexHull ℝ (rhombitrihexagonalSpec.tileVertexSet tile.val) :=
  rhombitrihexagonalSpec.tileRegion_eq_convexHull tile.val
    rhombitrihexagonal_convex_ccw_check tile.isLt (by norm_num)

theorem rhombitrihexagonal_polygons_tile_plane :
    CoversSpace
        (fundamentalCellCopies rhombitrihexagonalSpec.latticeU.toPlane
          rhombitrihexagonalSpec.latticeV.toPlane
          (fun tile : Fin rhombitrihexagonalSpec.cellTiles.size =>
            convexHull ℝ (rhombitrihexagonalSpec.tileVertexSet tile.val))) ∧
      InteriorsPairwiseDisjointIn
        (fundamentalCellCopies rhombitrihexagonalSpec.latticeU.toPlane
          rhombitrihexagonalSpec.latticeV.toPlane
          (fun tile : Fin rhombitrihexagonalSpec.cellTiles.size =>
            convexHull ℝ (rhombitrihexagonalSpec.tileVertexSet tile.val))) :=
  rhombitrihexagonalSpec.polygons_tile_plane_of_checks
    (by norm_num) rhombitrihexagonalCover
    (p3 (-1) 0 (-2) (-1)) (p3 1 1 1 1) (p3 1 0 (-2) (-1)) (p3 (-1) (-1) 1 1)
    rhombitrihexagonal_cell_cover_check
    rhombitrihexagonal_window_separated_check
    rhombitrihexagonal_strip_bounded_check
    rhombitrihexagonal_convex_ccw_check

end Tessella.Exact
