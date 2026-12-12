module

public import TessellaExact.PeriodicTilings
public import TessellaExact.Rhombitrihexagonal

/-!
# Certificates for the fixed periodic tilings

Each finite subdivision covers a fundamental parallelogram. The strip and
separation checks bound and test relative offsets for interior disjointness.
Hexagonal certificates use the exchanged basis without changing the model.
The earlier 4.6.12 certificates remain in `TessellaExact.PeriodicTilings`.
-/

public section

namespace TessellaExact

open PeriodicSpec

def squareCover : CoverTree :=
  (.leaf 0 0 0)

theorem square_cell_cover_check :
    squareSpec.checkCover squareCover
      squareSpec.cellEdges = true := by
  decide +kernel

theorem square_window_separated_check :
    squareSpec.windowSeparated = true := by
  decide +kernel

theorem square_strip_bounded_check :
    squareSpec.stripBounded
      (p2 0 0 0 0) (p2 1 0 0 0) (p2 0 0 0 0) (p2 1 0 1 0) = true := by
  decide +kernel

theorem square_convex_ccw_check :
    squareSpec.convexCCW = true := by
  decide +kernel

def truncatedSquareCover : CoverTree :=
  (.split 0 0 0 1
    (.split 0 0 0 3
      (.split 0 0 0 5
        (.split 0 0 0 7
          (.leaf 0 0 0)
          (.leaf 1 0 0))
        (.leaf 1 0 1))
      (.leaf 1 1 1))
    (.leaf 1 1 0))

theorem truncatedSquare_cell_cover_check :
    truncatedSquareSpec.checkCover truncatedSquareCover
      truncatedSquareSpec.cellEdges = true := by
  decide +kernel

theorem truncatedSquare_window_separated_check :
    truncatedSquareSpec.windowSeparated = true := by
  decide +kernel

theorem truncatedSquare_strip_bounded_check :
    truncatedSquareSpec.stripBounded
      (p2 (-1) 0 0 0) (p2 2 1 1 0) (p2 0 0 (-1) 0) (p2 1 1 2 1) = true := by
  decide +kernel

theorem truncatedSquare_convex_ccw_check :
    truncatedSquareSpec.convexCCW = true := by
  decide +kernel

def triangularCover : CoverTree :=
  (.split 0 0 0 1
    (.leaf 0 0 0)
    (.leaf 1 0 0))

theorem triangular_cell_cover_check :
    triangularSpec.checkCover triangularCover
      triangularSpec.cellEdges = true := by
  decide +kernel

theorem triangular_window_separated_check :
    triangularSpec.windowSeparated = true := by
  decide +kernel

theorem triangular_strip_bounded_check :
    triangularSpec.stripBounded
      (p3 0 0 0 0) (p3 2 0 0 0) (p3 0 0 0 0) (p3 1 0 0 1) = true := by
  decide +kernel

theorem triangular_convex_ccw_check :
    triangularSpec.convexCCW = true := by
  decide +kernel

def hexagonalCover : CoverTree :=
  (.split 0 0 1 3
    (.split 0 1 0 1
      (.split 0 1 0 0
        (.leaf 0 1 0)
        (.leaf 0 1 1))
      (.split 0 0 1 5
        (.leaf 0 0 1)
        (.leaf 0 1 1)))
    (.split 0 0 0 5
      (.leaf 0 0 0)
      (.leaf 0 1 0)))

theorem hexagonal_cell_cover_check :
    hexagonalSpec.swapBasis.checkCover hexagonalCover
      hexagonalSpec.swapBasis.cellEdges = true := by
  decide +kernel

theorem hexagonal_window_separated_check :
    hexagonalSpec.swapBasis.windowSeparated = true := by
  decide +kernel

theorem hexagonal_strip_bounded_check :
    hexagonalSpec.swapBasis.stripBounded
      (p3 (-1) 0 0 1) (p3 1 0 0 (-1)) (p3 (-1) 0 0 (-1)) (p3 1 0 0 1) = true := by
  decide +kernel

theorem hexagonal_convex_ccw_check :
    hexagonalSpec.convexCCW = true := by
  decide +kernel

def trihexagonalCover : CoverTree :=
  (.split 0 0 1 5
    (.split 0 0 1 4
      (.leaf 0 0 1)
      (.split 0 0 0 0
        (.leaf 0 0 0)
        (.leaf 1 0 0)))
    (.split 0 1 1 4
      (.split 0 1 1 3
        (.leaf 0 1 1)
        (.leaf 2 0 1))
      (.leaf 0 1 0)))

theorem trihexagonal_cell_cover_check :
    trihexagonalSpec.checkCover trihexagonalCover
      trihexagonalSpec.cellEdges = true := by
  decide +kernel

theorem trihexagonal_window_separated_check :
    trihexagonalSpec.windowSeparated = true := by
  decide +kernel

theorem trihexagonal_strip_bounded_check :
    trihexagonalSpec.stripBounded
      (p3 (-1) 0 0 1) (p3 3 0 0 (-1)) (p3 (-1) 0 0 (-1)) (p3 1 0 0 1) = true := by
  decide +kernel

theorem trihexagonal_convex_ccw_check :
    trihexagonalSpec.convexCCW = true := by
  decide +kernel

def elongatedTriangularCover : CoverTree :=
  (.split 0 0 0 2
    (.split 0 0 0 1
      (.leaf 0 0 0)
      (.leaf 0 1 0))
    (.split 1 0 0 1
      (.leaf 1 0 0)
      (.split 1 1 0 2
        (.leaf 1 1 0)
        (.leaf 2 0 0))))

theorem elongatedTriangular_cell_cover_check :
    elongatedTriangularSpec.checkCover elongatedTriangularCover
      elongatedTriangularSpec.cellEdges = true := by
  decide +kernel

theorem elongatedTriangular_window_separated_check :
    elongatedTriangularSpec.windowSeparated = true := by
  decide +kernel

theorem elongatedTriangular_strip_bounded_check :
    elongatedTriangularSpec.stripBounded
      (p3 0 0 2 0) (p3 2 0 0 0) (p3 0 0 0 0) (p3 1 0 2 1) = true := by
  decide +kernel

theorem elongatedTriangular_convex_ccw_check :
    elongatedTriangularSpec.convexCCW = true := by
  decide +kernel

def truncatedHexagonalCover : CoverTree :=
  (.split 0 0 1 1
    (.split 0 0 1 7
      (.split 0 1 1 5
        (.split 0 1 0 6
          (.split 0 0 1 9
            (.split 0 0 1 10
              (.split 0 0 1 11
                (.split 0 0 1 0
                  (.leaf 0 0 1)
                  (.leaf 0 1 1))
                (.split 2 0 1 2
                  (.leaf 2 0 1)
                  (.leaf 0 1 1)))
              (.split 2 0 1 1
                (.split 0 1 1 7
                  (.leaf 0 1 1)
                  (.leaf 2 0 1))
                (.split 0 1 0 2
                  (.leaf 0 1 0)
                  (.leaf 0 1 1))))
            (.leaf 0 1 0))
          (.leaf 0 0 0))
        (.split 0 0 0 3
          (.split 0 0 0 2
            (.split 1 0 0 2
              (.leaf 1 0 0)
              (.leaf 0 0 0))
            (.split 1 0 0 1
              (.leaf 1 0 0)
              (.leaf 0 0 1)))
          (.leaf 0 0 1)))
      (.leaf 0 0 0))
    (.leaf 0 1 1))

theorem truncatedHexagonal_cell_cover_check :
    truncatedHexagonalSpec.checkCover truncatedHexagonalCover
      truncatedHexagonalSpec.cellEdges = true := by
  decide +kernel

theorem truncatedHexagonal_window_separated_check :
    truncatedHexagonalSpec.windowSeparated = true := by
  decide +kernel

theorem truncatedHexagonal_strip_bounded_check :
    truncatedHexagonalSpec.stripBounded
      (p3 (-1) (-1) 1 1) (p3 3 1 (-1) (-1)) (p3 (-1) 0 (-2) (-1)) (p3 1 0 2 1) = true := by
  decide +kernel

theorem truncatedHexagonal_convex_ccw_check :
    truncatedHexagonalSpec.convexCCW = true := by
  decide +kernel

def snubSquareCover : CoverTree :=
  (.split 5 1 0 1
    (.split 3 0 0 2
      (.split 2 0 1 1
        (.leaf 2 0 1)
        (.split 1 0 0 0
          (.split 1 0 0 1
            (.leaf 1 0 0)
            (.split 4 1 0 2
              (.leaf 4 1 0)
              (.leaf 0 1 0)))
          (.split 3 0 0 0
            (.leaf 3 0 0)
            (.split 5 1 0 2
              (.leaf 5 1 0)
              (.leaf 0 1 0)))))
      (.split 0 0 0 2
        (.leaf 0 0 0)
        (.split 2 0 1 0
          (.leaf 2 0 1)
          (.leaf 4 0 0))))
    (.split 0 0 0 0
      (.leaf 0 0 0)
      (.split 1 0 (-1) 3
        (.leaf 1 0 (-1))
        (.leaf 2 0 0))))

theorem snubSquare_cell_cover_check :
    snubSquareSpec.checkCover snubSquareCover
      snubSquareSpec.cellEdges = true := by
  decide +kernel

theorem snubSquare_window_separated_check :
    snubSquareSpec.windowSeparated = true := by
  decide +kernel

theorem snubSquare_strip_bounded_check :
    snubSquareSpec.stripBounded
      (p3 0 (-1) 1 0) (p3 3 1 1 1) (p3 1 0 0 (-1)) (p3 3 0 2 1) = true := by
  decide +kernel

theorem snubSquare_convex_ccw_check :
    snubSquareSpec.convexCCW = true := by
  decide +kernel

def snubHexagonalCover : CoverTree :=
  (.split 0 0 1 5
    (.split 0 0 1 3
      (.split 0 0 1 4
        (.leaf 0 0 1)
        (.leaf 8 0 0))
      (.split 6 0 0 0
        (.split 2 0 0 0
          (.leaf 2 0 0)
          (.split 6 0 0 2
            (.leaf 6 0 0)
            (.leaf 7 0 0)))
        (.split 1 0 0 2
          (.split 3 0 0 0
            (.leaf 3 0 0)
            (.leaf 1 0 0))
          (.leaf 0 0 0))))
    (.split 4 1 0 2
      (.split 3 1 0 2
        (.split 0 1 1 3
          (.leaf 0 1 1)
          (.split 3 1 0 0
            (.leaf 3 1 0)
            (.leaf 1 1 0)))
        (.split 4 1 0 1
          (.leaf 4 1 0)
          (.split 6 0 1 2
            (.leaf 6 0 1)
            (.leaf 7 0 1))))
      (.split 5 1 0 0
        (.leaf 5 1 0)
        (.leaf 0 1 0))))

theorem snubHexagonal_cell_cover_check :
    snubHexagonalSpec.checkCover snubHexagonalCover
      snubHexagonalSpec.cellEdges = true := by
  decide +kernel

theorem snubHexagonal_window_separated_check :
    snubHexagonalSpec.windowSeparated = true := by
  decide +kernel

theorem snubHexagonal_strip_bounded_check :
    snubHexagonalSpec.stripBounded
      (p3 0 0 0 2) (p3 3 0 0 (-1)) (p3 (-1) 0 0 (-1)) (p3 2 0 0 2) = true := by
  decide +kernel

theorem snubHexagonal_convex_ccw_check :
    snubHexagonalSpec.convexCCW = true := by
  decide +kernel

def rhombitrihexagonalCover : CoverTree :=
  (.split 2 1 0 0
    (.split 2 1 0 3
      (.split 2 1 0 2
        (.leaf 2 1 0)
        (.leaf 0 1 1))
      (.split 3 1 1 3
        (.split 3 1 1 2
          (.split 3 1 1 1
            (.split 3 1 1 0
              (.leaf 3 1 1)
              (.leaf 0 1 1))
            (.split 0 1 1 3
              (.leaf 0 1 1)
              (.split 4 0 1 2
                (.split 2 0 0 1
                  (.split 0 0 1 5
                    (.leaf 0 0 1)
                    (.leaf 2 0 0))
                  (.leaf 4 0 1))
                (.split 1 0 1 0
                  (.leaf 1 0 1)
                  (.leaf 0 0 1)))))
          (.split 0 0 0 2
            (.leaf 0 0 0)
            (.leaf 2 0 0)))
        (.split 5 0 0 0
          (.leaf 5 0 0)
          (.split 1 0 0 0
            (.leaf 1 0 0)
            (.leaf 0 0 0)))))
    (.split 0 1 0 3
      (.leaf 0 1 0)
      (.leaf 1 0 0)))

theorem rhombitrihexagonal_cell_cover_check :
    rhombitrihexagonalSpec.checkCover rhombitrihexagonalCover
      rhombitrihexagonalSpec.cellEdges = true := by
  decide +kernel

theorem rhombitrihexagonal_window_separated_check :
    rhombitrihexagonalSpec.windowSeparated = true := by
  decide +kernel

theorem rhombitrihexagonal_strip_bounded_check :
    rhombitrihexagonalSpec.stripBounded
      (p3 (-1) 0 (-2) (-1)) (p3 1 1 1 1) (p3 1 0 (-2) (-1)) (p3 (-1) (-1) 1 1) = true := by
  decide +kernel

theorem rhombitrihexagonal_convex_ccw_check :
    rhombitrihexagonalSpec.convexCCW = true := by
  decide +kernel

end TessellaExact
