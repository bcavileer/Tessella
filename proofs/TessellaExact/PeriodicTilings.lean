module

public import TessellaExact.PeriodicLattice

/-!
# Exact periodic tiling specifications over `ℤ[√2]` and `ℤ[√3]`

Defines all remaining uniform periodic tilings in Tessella as `PeriodicSpec`
instances (alongside `rhombitrihexagonalSpec` in `Rhombitrihexagonal.lean`),
proving tile regularity and infinite-lattice distinct edge-partner matching
for every cell `(i, j) ∈ ℤ × ℤ`.
-/

public section

namespace TessellaExact

@[expose, inline] def q2 (a b : Int) : QuadraticInt 2 := ⟨a, b⟩
@[expose, inline] def q3 (a b : Int) : QuadraticInt 3 := ⟨a, b⟩
@[expose, inline] def p2 (ax bx ay by_ : Int) : PointQ 2 := ⟨q2 ax bx, q2 ay by_⟩
@[expose, inline] def p3 (ax bx ay by_ : Int) : PointQ 3 := ⟨q3 ax bx, q3 ay by_⟩

/-! ### `ℤ[√2]` tilings: `4.4.4.4` and `4.8.8` -/

/-- Square tiling (`4.4.4.4`) over `ℤ[√2]` (unit edge length). -/
@[expose] def squareSpec : PeriodicSpec 2 where
  latticeU := p2 1 0 0 0
  latticeV := p2 0 0 1 0
  cellTiles := #[
    { sides := 4, vertices := #[p2 0 0 0 0, p2 1 0 0 0, p2 1 0 1 0, p2 0 0 1 0] }
  ]
  edgeLengthSq := q2 1 0
  expectedInteriorDot
    | 4 => some (q2 0 0)
    | _ => none

theorem square_cell_regular :
    squareSpec.cellTiles.toList.all squareSpec.tileIsRegular = true := by rfl

theorem square_all_base_edges_match :
    squareSpec.allBaseEdgesMatchDistinct = true := by rfl

theorem square_infinite_lattice_edge_partners :
    squareSpec.InfiniteEdgeMatched :=
  squareSpec.infinite_lattice_edge_partners square_all_base_edges_match

/-- Truncated square tiling (`4.8.8`) over `ℤ[√2]` (edge length `√2`, `edgeLengthSq = 2`). -/
@[expose] def truncatedSquareSpec : PeriodicSpec 2 where
  latticeU := p2 2 1 0 0
  latticeV := p2 0 0 2 1
  cellTiles := #[
    { sides := 8, vertices := #[
        p2 1 0 0 0, p2 1 1 0 0, p2 2 1 1 0, p2 2 1 1 1,
        p2 1 1 2 1, p2 1 0 2 1, p2 0 0 1 1, p2 0 0 1 0
      ] },
    { sides := 4, vertices := #[
        p2 1 0 0 0, p2 0 0 1 0, p2 (-1) 0 0 0, p2 0 0 (-1) 0
      ] }
  ]
  edgeLengthSq := q2 2 0
  expectedInteriorDot
    | 4 => some (q2 0 0)
    | 8 => some (q2 0 (-1))
    | _ => none

theorem truncatedSquare_cell_regular :
    truncatedSquareSpec.cellTiles.toList.all truncatedSquareSpec.tileIsRegular = true := by rfl

theorem truncatedSquare_all_base_edges_match :
    truncatedSquareSpec.allBaseEdgesMatchDistinct = true := by rfl

theorem truncatedSquare_infinite_lattice_edge_partners :
    truncatedSquareSpec.InfiniteEdgeMatched :=
  truncatedSquareSpec.infinite_lattice_edge_partners truncatedSquare_all_base_edges_match

/-! ### `ℤ[√3]` tilings (doubled coordinates, `edgeLengthSq = 4`) -/

@[expose] def expectedDot3 : Nat → Option (QuadraticInt 3)
  | 3 => some (q3 2 0)
  | 4 => some (q3 0 0)
  | 6 => some (q3 (-2) 0)
  | 12 => some (q3 0 (-2))
  | _ => none

/-- Equilateral triangular tiling (`3⁶`) over doubled `ℤ[√3]`. -/
@[expose] def triangularSpec : PeriodicSpec 3 where
  latticeU := p3 2 0 0 0
  latticeV := p3 1 0 0 1
  cellTiles := #[
    { sides := 3, vertices := #[p3 0 0 0 0, p3 2 0 0 0, p3 1 0 0 1] },
    { sides := 3, vertices := #[p3 3 0 0 1, p3 1 0 0 1, p3 2 0 0 0] }
  ]
  edgeLengthSq := q3 4 0
  expectedInteriorDot := expectedDot3

theorem triangular_cell_regular :
    triangularSpec.cellTiles.toList.all triangularSpec.tileIsRegular = true := by rfl

theorem triangular_all_base_edges_match :
    triangularSpec.allBaseEdgesMatchDistinct = true := by rfl

theorem triangular_infinite_lattice_edge_partners :
    triangularSpec.InfiniteEdgeMatched :=
  triangularSpec.infinite_lattice_edge_partners triangular_all_base_edges_match

/-- Hexagonal tiling (`6³`) over doubled `ℤ[√3]`. -/
@[expose] def hexagonalSpec : PeriodicSpec 3 where
  latticeU := p3 3 0 0 1
  latticeV := p3 3 0 0 (-1)
  cellTiles := #[
    { sides := 6, vertices := #[
        p3 2 0 0 0, p3 1 0 0 1, p3 (-1) 0 0 1,
        p3 (-2) 0 0 0, p3 (-1) 0 0 (-1), p3 1 0 0 (-1)
      ] }
  ]
  edgeLengthSq := q3 4 0
  expectedInteriorDot := expectedDot3

theorem hexagonal_cell_regular :
    hexagonalSpec.cellTiles.toList.all hexagonalSpec.tileIsRegular = true := by rfl

theorem hexagonal_all_base_edges_match :
    hexagonalSpec.allBaseEdgesMatchDistinct = true := by rfl

theorem hexagonal_infinite_lattice_edge_partners :
    hexagonalSpec.InfiniteEdgeMatched :=
  hexagonalSpec.infinite_lattice_edge_partners hexagonal_all_base_edges_match

/-- Trihexagonal / kagome tiling (`3.6.3.6`) over doubled `ℤ[√3]`. -/
@[expose] def trihexagonalSpec : PeriodicSpec 3 where
  latticeU := p3 4 0 0 0
  latticeV := p3 2 0 0 2
  cellTiles := #[
    { sides := 6, vertices := #[
        p3 2 0 0 0, p3 1 0 0 1, p3 (-1) 0 0 1,
        p3 (-2) 0 0 0, p3 (-1) 0 0 (-1), p3 1 0 0 (-1)
      ] },
    { sides := 3, vertices := #[p3 2 0 0 0, p3 3 0 0 1, p3 1 0 0 1] },
    { sides := 3, vertices := #[p3 2 0 0 0, p3 1 0 0 (-1), p3 3 0 0 (-1)] }
  ]
  edgeLengthSq := q3 4 0
  expectedInteriorDot := expectedDot3

theorem trihexagonal_cell_regular :
    trihexagonalSpec.cellTiles.toList.all trihexagonalSpec.tileIsRegular = true := by rfl

theorem trihexagonal_all_base_edges_match :
    trihexagonalSpec.allBaseEdgesMatchDistinct = true := by rfl

theorem trihexagonal_infinite_lattice_edge_partners :
    trihexagonalSpec.InfiniteEdgeMatched :=
  trihexagonalSpec.infinite_lattice_edge_partners trihexagonal_all_base_edges_match

/-- Elongated triangular tiling (`3³.4²`) over doubled `ℤ[√3]`. -/
@[expose] def elongatedTriangularSpec : PeriodicSpec 3 where
  latticeU := p3 2 0 0 0
  latticeV := p3 1 0 2 1
  cellTiles := #[
    { sides := 4, vertices := #[p3 0 0 0 0, p3 2 0 0 0, p3 2 0 2 0, p3 0 0 2 0] },
    { sides := 3, vertices := #[p3 0 0 2 0, p3 2 0 2 0, p3 1 0 2 1] },
    { sides := 3, vertices := #[p3 2 0 2 0, p3 3 0 2 1, p3 1 0 2 1] }
  ]
  edgeLengthSq := q3 4 0
  expectedInteriorDot := expectedDot3

theorem elongatedTriangular_cell_regular :
    elongatedTriangularSpec.cellTiles.toList.all
      elongatedTriangularSpec.tileIsRegular = true := by rfl

theorem elongatedTriangular_all_base_edges_match :
    elongatedTriangularSpec.allBaseEdgesMatchDistinct = true := by rfl

theorem elongatedTriangular_infinite_lattice_edge_partners :
    elongatedTriangularSpec.InfiniteEdgeMatched :=
  elongatedTriangularSpec.infinite_lattice_edge_partners elongatedTriangular_all_base_edges_match

/-- Truncated hexagonal tiling (`3.12²`) over doubled `ℤ[√3]`. -/
@[expose] def truncatedHexagonalSpec : PeriodicSpec 3 where
  latticeU := p3 4 2 0 0
  latticeV := p3 2 1 3 2
  cellTiles := #[
    { sides := 12, vertices := #[
        p3 2 1 (-1) 0, p3 2 1 1 0, p3 1 1 1 1, p3 1 0 2 1,
        p3 (-1) 0 2 1, p3 (-1) (-1) 1 1, p3 (-2) (-1) 1 0, p3 (-2) (-1) (-1) 0,
        p3 (-1) (-1) (-1) (-1), p3 (-1) 0 (-2) (-1), p3 1 0 (-2) (-1), p3 1 1 (-1) (-1)
      ] },
    { sides := 3, vertices := #[p3 2 1 1 0, p3 3 1 1 1, p3 1 1 1 1] },
    { sides := 3, vertices := #[p3 2 1 (-1) 0, p3 1 1 (-1) (-1), p3 3 1 (-1) (-1)] }
  ]
  edgeLengthSq := q3 4 0
  expectedInteriorDot := expectedDot3

theorem truncatedHexagonal_cell_regular :
    truncatedHexagonalSpec.cellTiles.toList.all
      truncatedHexagonalSpec.tileIsRegular = true := by rfl

theorem truncatedHexagonal_all_base_edges_match :
    truncatedHexagonalSpec.allBaseEdgesMatchDistinct = true := by rfl

theorem truncatedHexagonal_infinite_lattice_edge_partners :
    truncatedHexagonalSpec.InfiniteEdgeMatched :=
  truncatedHexagonalSpec.infinite_lattice_edge_partners truncatedHexagonal_all_base_edges_match

/-- Snub square tiling (`3².4.3.4`, rotated `-15°` so square 1 is axis-aligned)
over doubled `ℤ[√3]`. -/
@[expose] def snubSquareSpec : PeriodicSpec 3 where
  latticeU := p3 2 1 (-1) 0
  latticeV := p3 1 0 2 1
  cellTiles := #[
    -- Square 1 (axis-aligned)
    { sides := 4, vertices := #[p3 0 0 0 0, p3 2 0 0 0, p3 2 0 2 0, p3 0 0 2 0] },
    -- Square 2 (tilted 30°)
    { sides := 4, vertices := #[p3 2 0 2 0, p3 2 1 1 0, p3 3 1 1 1, p3 3 0 2 1] },
    -- Four equilateral triangles on the edges of Square 1
    { sides := 3, vertices := #[p3 0 0 0 0, p3 1 0 0 (-1), p3 2 0 0 0] },
    { sides := 3, vertices := #[p3 2 0 0 0, p3 2 1 1 0, p3 2 0 2 0] },
    { sides := 3, vertices := #[p3 2 0 2 0, p3 1 0 2 1, p3 0 0 2 0] },
    { sides := 3, vertices := #[p3 0 0 2 0, p3 0 (-1) 1 0, p3 0 0 0 0] }
  ]
  edgeLengthSq := q3 4 0
  expectedInteriorDot := expectedDot3

theorem snubSquare_cell_regular :
    snubSquareSpec.cellTiles.toList.all snubSquareSpec.tileIsRegular = true := by rfl

theorem snubSquare_all_base_edges_match :
    snubSquareSpec.allBaseEdgesMatchDistinct = true := by rfl

theorem snubSquare_infinite_lattice_edge_partners :
    snubSquareSpec.InfiniteEdgeMatched :=
  snubSquareSpec.infinite_lattice_edge_partners snubSquare_all_base_edges_match

/-- Snub hexagonal tiling (`3⁴.6`, index-7 chiral superlattice on the
triangular lattice) over doubled `ℤ[√3]`. -/
@[expose] def snubHexagonalSpec : PeriodicSpec 3 where
  latticeU := p3 5 0 0 (-1)
  latticeV := p3 4 0 0 2
  cellTiles := #[
    -- Hexagon at the origin
    { sides := 6, vertices := #[
        p3 2 0 0 0, p3 1 0 0 1, p3 (-1) 0 0 1,
        p3 (-2) 0 0 0, p3 (-1) 0 0 (-1), p3 1 0 0 (-1)
      ] },
    -- 8 surrounding equilateral triangles completing the index-7 fundamental cell
    { sides := 3, vertices := #[p3 2 0 0 0, p3 3 0 0 1, p3 1 0 0 1] },
    { sides := 3, vertices := #[p3 2 0 0 0, p3 4 0 0 0, p3 3 0 0 1] },
    { sides := 3, vertices := #[p3 1 0 0 1, p3 3 0 0 1, p3 2 0 0 2] },
    { sides := 3, vertices := #[p3 1 0 0 1, p3 2 0 0 2, p3 0 0 0 2] },
    { sides := 3, vertices := #[p3 (-1) 0 0 1, p3 1 0 0 1, p3 0 0 0 2] },
    { sides := 3, vertices := #[p3 2 0 0 0, p3 1 0 0 (-1), p3 3 0 0 (-1)] },
    { sides := 3, vertices := #[p3 2 0 0 0, p3 3 0 0 (-1), p3 4 0 0 0] },
    { sides := 3, vertices := #[p3 3 0 0 1, p3 4 0 0 0, p3 5 0 0 1] }
  ]
  edgeLengthSq := q3 4 0
  expectedInteriorDot := expectedDot3

theorem snubHexagonal_cell_regular :
    snubHexagonalSpec.cellTiles.toList.all snubHexagonalSpec.tileIsRegular = true := by rfl

theorem snubHexagonal_all_base_edges_match :
    snubHexagonalSpec.allBaseEdgesMatchDistinct = true := by rfl

theorem snubHexagonal_infinite_lattice_edge_partners :
    snubHexagonalSpec.InfiniteEdgeMatched :=
  snubHexagonalSpec.infinite_lattice_edge_partners snubHexagonal_all_base_edges_match

/-- Interior-dot data for the `4.6.12` cell, whose exact edge length is 4. -/
@[expose] def expectedDot4612 : Nat → Option (QuadraticInt 3)
  | 4 => some (q3 0 0)
  | 6 => some (q3 (-8) 0)
  | 12 => some (q3 0 (-8))
  | _ => none

/-- The omnitruncated hexagonal tiling (`4.6.12`) over `ℤ[√3]`.

The cell is the Wythoff construction from the incenter of a `(6, 3, 2)`
Coxeter chamber. Its six tiles are one dodecagon, two hexagons and three
squares. Coordinates are doubled so all coefficients are integers; the
resulting exact edge length is 4. The lattice determinant and total regular
tile area both equal `144 + 96√3`; this is an independent area check, not a
coverage theorem. -/
@[expose] def truncatedTrihexagonalSpec : PeriodicSpec 3 where
  latticeU := p3 6 6 6 2
  latticeV := p3 0 0 12 4
  cellTiles := #[
    { sides := 12, vertices := #[
        p3 2 0 2 0, p3 2 2 4 0, p3 4 2 4 2, p3 4 2 8 2,
        p3 2 2 8 4, p3 2 0 10 4, p3 (-2) 0 10 4, p3 (-2) (-2) 8 4,
        p3 (-4) (-2) 8 2, p3 (-4) (-2) 4 2, p3 (-2) (-2) 4 0,
        p3 (-2) 0 2 0
      ] },
    { sides := 6, vertices := #[
        p3 4 2 4 2, p3 4 4 2 2, p3 4 6 4 2,
        p3 4 6 8 2, p3 4 4 10 2, p3 4 2 8 2
      ] },
    { sides := 6, vertices := #[
        p3 2 2 8 4, p3 2 4 10 4, p3 2 4 14 4,
        p3 2 2 16 4, p3 2 0 14 4, p3 2 0 10 4
      ] },
    { sides := 4, vertices := #[
        p3 2 0 2 0, p3 (-2) 0 2 0, p3 (-2) 0 (-2) 0, p3 2 0 (-2) 0
      ] },
    { sides := 4, vertices := #[
        p3 2 2 8 4, p3 4 2 8 2, p3 4 4 10 2, p3 2 4 10 4
      ] },
    { sides := 4, vertices := #[
        p3 (-4) (-2) 8 2, p3 (-2) (-2) 8 4,
        p3 (-2) (-4) 10 4, p3 (-4) (-4) 10 2
      ] }
  ]
  edgeLengthSq := q3 16 0
  expectedInteriorDot := expectedDot4612

theorem truncatedTrihexagonal_cell_regular :
    truncatedTrihexagonalSpec.cellTiles.toList.all
      truncatedTrihexagonalSpec.tileIsRegular = true := by
  rfl

theorem truncatedTrihexagonal_all_base_edges_match :
    truncatedTrihexagonalSpec.allBaseEdgesMatchDistinct = true := by
  rfl

/-- Every exact edge in every lattice cell has a distinct reversed partner. -/
theorem truncatedTrihexagonal_infinite_lattice_edge_partners :
    truncatedTrihexagonalSpec.InfiniteEdgeMatched :=
  truncatedTrihexagonalSpec.infinite_lattice_edge_partners
    truncatedTrihexagonal_all_base_edges_match

end TessellaExact
