module

public import Tessella.Exact.Tilings.Periodic.Lattice
public import Tessella.Exact.Tilings.Periodic.Cover

/-!
# Exact periodic tiling specifications over `ℤ[√2]` and `ℤ[√3]`

Defines all remaining uniform periodic tilings in Tessella as {lit}`PeriodicSpec`
instances (alongside {lit}`rhombitrihexagonalSpec` in `Rhombitrihexagonal.lean`),
proving tile regularity and infinite-lattice distinct edge-partner matching
for every cell {lit}`(i, j) ∈ ℤ × ℤ`.
-/

public section

namespace Tessella.Exact

@[expose, inline] def q2 (a b : Int) : QuadraticInt 2 := ⟨a, b⟩
@[expose, inline] def q3 (a b : Int) : QuadraticInt 3 := ⟨a, b⟩
@[expose, inline] def p2 (ax bx ay by_ : Int) : PointQ 2 := ⟨q2 ax bx, q2 ay by_⟩
@[expose, inline] def p3 (ax bx ay by_ : Int) : PointQ 3 := ⟨q3 ax bx, q3 ay by_⟩

/-! ## `ℤ[√2]` tilings: {lit}`4.4.4.4` and {lit}`4.8.8` -/

/-- Square tiling ({lit}`4.4.4.4`) over `ℤ[√2]` (unit edge length). -/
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

/-- Truncated square tiling ({lit}`4.8.8`) over `ℤ[√2]` (edge length `√2`, {lit}`edgeLengthSq = 2`). -/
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

/-! ## `ℤ[√3]` tilings (doubled coordinates, {lit}`edgeLengthSq = 4`) -/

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

/-- Trihexagonal / kagome tiling ({lit}`3.6.3.6`) over doubled `ℤ[√3]`. -/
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

/-- Interior-dot data for the {lit}`4.6.12` cell, whose exact edge length is 4. -/
@[expose] def expectedDot4612 : Nat → Option (QuadraticInt 3)
  | 4 => some (q3 0 0)
  | 6 => some (q3 (-8) 0)
  | 12 => some (q3 0 (-8))
  | _ => none

/-- The omnitruncated hexagonal tiling ({lit}`4.6.12`) over `ℤ[√3]`.

The cell is the Wythoff construction from the incenter of a {lean}`(6, 3, 2)`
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

/-- Every base-cell vertex of the exact 4.6.12 specification has exactly one
square, one hexagon and one dodecagon corner among the surrounding 3×3 cells.
This is a finite local incidence result; the search-window completeness and
plane coverage are separate properties. -/
theorem truncatedTrihexagonal_vertex_incidence_in_window :
    ∀ t, t < truncatedTrihexagonalSpec.cellTiles.size →
      ∀ e, e < truncatedTrihexagonalSpec.cellTiles[t]!.vertices.size →
        let target := truncatedTrihexagonalSpec.cellTiles[t]!.vertices.toList[e]!
        (truncatedTrihexagonalSpec.vertexSidesInWindow target).length = 3 ∧
        truncatedTrihexagonalSpec.vertexSideCountInWindow target 4 = 1 ∧
        truncatedTrihexagonalSpec.vertexSideCountInWindow target 6 = 1 ∧
        truncatedTrihexagonalSpec.vertexSideCountInWindow target 12 = 1 := by
  decide

/-- Coordinate bounds for every vertex in the exact 4.6.12 base cell. -/
theorem truncatedTrihexagonal_vertex_coordinate_bounds :
    ∀ t, t < truncatedTrihexagonalSpec.cellTiles.size →
      ∀ e, e < truncatedTrihexagonalSpec.cellTiles[t]!.vertices.size →
        -4 ≤ truncatedTrihexagonalSpec.cellTiles[t]!.vertices.toList[e]!.x.a ∧
        truncatedTrihexagonalSpec.cellTiles[t]!.vertices.toList[e]!.x.a ≤ 4 ∧
        0 ≤ truncatedTrihexagonalSpec.cellTiles[t]!.vertices.toList[e]!.y.b ∧
        truncatedTrihexagonalSpec.cellTiles[t]!.vertices.toList[e]!.y.b ≤ 4 := by
  decide

/-- Any base-cell corner coinciding with a base-cell vertex must come from
one of the surrounding 3×3 cells. The x-coordinate bounds the first lattice
index; the y-coordinate then bounds the second. -/
theorem truncatedTrihexagonal_vertex_window_exhaustive :
    ∀ t₀, t₀ < truncatedTrihexagonalSpec.cellTiles.size →
      ∀ e₀, e₀ < truncatedTrihexagonalSpec.cellTiles[t₀]!.vertices.size →
        ∀ t, t < truncatedTrihexagonalSpec.cellTiles.size →
          ∀ e, e < truncatedTrihexagonalSpec.cellTiles[t]!.vertices.size →
            ∀ di dj : Int,
              truncatedTrihexagonalSpec.cellTiles[t]!.vertices.toList[e]! +
                  truncatedTrihexagonalSpec.cellOffset di dj =
                truncatedTrihexagonalSpec.cellTiles[t₀]!.vertices.toList[e₀]! →
              -1 ≤ di ∧ di ≤ 1 ∧ -1 ≤ dj ∧ dj ≤ 1 := by
  intro t₀ ht₀ e₀ he₀ t ht e he di dj hcorner
  obtain ⟨hxa, hxa', hyb, hyb'⟩ :=
    truncatedTrihexagonal_vertex_coordinate_bounds t ht e he
  obtain ⟨hxa₀, hxa₀', hyb₀, hyb₀'⟩ :=
    truncatedTrihexagonal_vertex_coordinate_bounds t₀ ht₀ e₀ he₀
  have hx := congrArg (fun p : PointQ 3 => p.x.a) hcorner
  have hy := congrArg (fun p : PointQ 3 => p.y.b) hcorner
  change truncatedTrihexagonalSpec.cellTiles[t]!.vertices.toList[e]!.x.a +
      (di * 6 + dj * 0) =
    truncatedTrihexagonalSpec.cellTiles[t₀]!.vertices.toList[e₀]!.x.a at hx
  change truncatedTrihexagonalSpec.cellTiles[t]!.vertices.toList[e]!.y.b +
      (di * 2 + dj * 4) =
    truncatedTrihexagonalSpec.cellTiles[t₀]!.vertices.toList[e₀]!.y.b at hy
  simp only [Int.mul_zero, Int.add_zero] at hx
  omega

/-- The complete corner incidence at every base-cell vertex of the
4.6.12 specification: the exhaustive 3×3 window contains exactly one square,
one hexagon and one dodecagon corner, and no incident corners can lie outside
that window. -/
theorem truncatedTrihexagonal_base_vertex_configuration :
    ∀ t₀, t₀ < truncatedTrihexagonalSpec.cellTiles.size →
      ∀ e₀, e₀ < truncatedTrihexagonalSpec.cellTiles[t₀]!.vertices.size →
        let target := truncatedTrihexagonalSpec.cellTiles[t₀]!.vertices.toList[e₀]!
        (truncatedTrihexagonalSpec.vertexSidesInWindow target).length = 3 ∧
        truncatedTrihexagonalSpec.vertexSideCountInWindow target 4 = 1 ∧
        truncatedTrihexagonalSpec.vertexSideCountInWindow target 6 = 1 ∧
        truncatedTrihexagonalSpec.vertexSideCountInWindow target 12 = 1 ∧
        ∀ t, t < truncatedTrihexagonalSpec.cellTiles.size →
          ∀ e, e < truncatedTrihexagonalSpec.cellTiles[t]!.vertices.size →
            ∀ di dj : Int,
              truncatedTrihexagonalSpec.cellTiles[t]!.vertices.toList[e]! +
                  truncatedTrihexagonalSpec.cellOffset di dj = target →
                -1 ≤ di ∧ di ≤ 1 ∧ -1 ≤ dj ∧ dj ≤ 1 := by
  intro t₀ ht₀ e₀ he₀
  obtain ⟨hlen, h4, h6, h12⟩ :=
    truncatedTrihexagonal_vertex_incidence_in_window t₀ ht₀ e₀ he₀
  refine ⟨hlen, h4, h6, h12, ?_⟩
  intro t ht e he di dj hcorner
  exact truncatedTrihexagonal_vertex_window_exhaustive
    t₀ ht₀ e₀ he₀ t ht e he di dj hcorner

/-- Exact subdivision certificate covering one fundamental cell by nearby
translates of the six {lit}`4.6.12` tiles. -/
@[expose] def truncatedTrihexagonalCover : PeriodicSpec.CoverTree :=
  PeriodicSpec.CoverTree.split 1 0 0 0
    (PeriodicSpec.CoverTree.split 2 0 0 2
      (PeriodicSpec.CoverTree.split 1 0 0 2
        (PeriodicSpec.CoverTree.split 2 0 0 4
          (PeriodicSpec.CoverTree.split 0 1 0 0
            (PeriodicSpec.CoverTree.split 0 0 0 6
              (PeriodicSpec.CoverTree.split 0 0 0 4
                (PeriodicSpec.CoverTree.split 1 0 0 4
                  (PeriodicSpec.CoverTree.split 0 0 0 2
                    (PeriodicSpec.CoverTree.leaf 0 0 0)
                    (PeriodicSpec.CoverTree.leaf 1 0 0))
                  (PeriodicSpec.CoverTree.split 0 0 0 3
                    (PeriodicSpec.CoverTree.leaf 0 0 0)
                    (PeriodicSpec.CoverTree.leaf 4 0 0)))
                (PeriodicSpec.CoverTree.split 4 0 0 3
                  (PeriodicSpec.CoverTree.split 1 0 0 4
                    (PeriodicSpec.CoverTree.split 0 1 0 10
                      (PeriodicSpec.CoverTree.leaf 0 1 0)
                      (PeriodicSpec.CoverTree.leaf 1 0 0))
                    (PeriodicSpec.CoverTree.split 0 1 0 9
                      (PeriodicSpec.CoverTree.leaf 0 1 0)
                      (PeriodicSpec.CoverTree.leaf 4 0 0)))
                  (PeriodicSpec.CoverTree.split 2 0 0 1
                    (PeriodicSpec.CoverTree.leaf 2 0 0)
                    (PeriodicSpec.CoverTree.leaf 0 1 0))))
              (PeriodicSpec.CoverTree.leaf 2 0 0))
            (PeriodicSpec.CoverTree.leaf 1 0 0))
          (PeriodicSpec.CoverTree.split 0 0 0 5
            (PeriodicSpec.CoverTree.leaf 0 0 0)
            (PeriodicSpec.CoverTree.leaf 3 0 1)))
        (PeriodicSpec.CoverTree.split 0 1 0 11
          (PeriodicSpec.CoverTree.leaf 0 1 0)
          (PeriodicSpec.CoverTree.leaf 3 1 0)))
      (PeriodicSpec.CoverTree.split 1 0 1 0
        (PeriodicSpec.CoverTree.split 3 1 1 1
          (PeriodicSpec.CoverTree.split 0 1 0 5
            (PeriodicSpec.CoverTree.leaf 0 1 0)
            (PeriodicSpec.CoverTree.leaf 3 1 1))
          (PeriodicSpec.CoverTree.split 0 1 0 6
            (PeriodicSpec.CoverTree.leaf 0 1 0)
            (PeriodicSpec.CoverTree.leaf 1 0 1)))
        (PeriodicSpec.CoverTree.split 5 1 0 0
          (PeriodicSpec.CoverTree.leaf 5 1 0)
          (PeriodicSpec.CoverTree.leaf 0 1 0))))
    (PeriodicSpec.CoverTree.split 2 0 (-1) 2
      (PeriodicSpec.CoverTree.split 2 0 (-1) 4
        (PeriodicSpec.CoverTree.split 2 0 (-1) 3
          (PeriodicSpec.CoverTree.leaf 2 0 (-1))
          (PeriodicSpec.CoverTree.leaf 0 0 0))
        (PeriodicSpec.CoverTree.split 3 0 0 0
          (PeriodicSpec.CoverTree.leaf 3 0 0)
          (PeriodicSpec.CoverTree.leaf 0 0 0)))
      (PeriodicSpec.CoverTree.split 0 0 0 1
        (PeriodicSpec.CoverTree.leaf 0 0 0)
        (PeriodicSpec.CoverTree.leaf 5 1 (-1))))

/-- The kernel checks that the finite subdivision tree covers the fundamental
parallelogram using the exact six-tile model. -/
theorem truncatedTrihexagonal_cell_cover_check :
    truncatedTrihexagonalSpec.checkCover truncatedTrihexagonalCover
      truncatedTrihexagonalSpec.cellEdges = true := by
  decide +kernel

/-- The kernel checks a separating supporting line for every ordered pair of
distinct tiles in the neighboring {lit}`3 × 3` cell window. -/
theorem truncatedTrihexagonal_window_separated_check :
    truncatedTrihexagonalSpec.windowSeparated = true := by
  decide +kernel

/-- The kernel checks exact support bounds proving that offsets outside the
neighboring {lit}`3 × 3` window cannot intersect the base tiles. -/
theorem truncatedTrihexagonal_strip_bounded_check :
    truncatedTrihexagonalSpec.stripBounded
      (p3 (-4) (-4) 10 2) (p3 4 6 4 2)
      (p3 2 0 (-2) 0) (p3 (-2) (-4) 10 4) = true := by
  decide +kernel

/-- The kernel checks that all six specified cyclic vertex lists are strictly
convex and counterclockwise. -/
theorem truncatedTrihexagonal_convex_ccw_check :
    truncatedTrihexagonalSpec.convexCCW = true := by
  decide +kernel


/-! ## Rhombitrihexagonal ({lit}`3.4.6.4`) over doubled `ℤ[√3]` -/

/-- Exact {lit}`3.4.6.4` rhombitrihexagonal periodic specification over doubled
`ℤ[√3]` coordinates (edge length 2 in `ℤ[√3]`, i.e. 1 after dividing by 2). -/
@[expose] def rhombiHexVertices : Array (PointQ 3) := #[
  ⟨⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨0, 1⟩⟩,
  ⟨⟨-1, 0⟩, ⟨0, 1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨0, -1⟩⟩,
  ⟨⟨1, 0⟩, ⟨0, -1⟩⟩
]

@[expose] def rhombiSquareOn (a b : PointQ 3) : PeriodicTile 3 :=
  let offset := PointQ.rotateClockwise (b - a)
  { sides := 4, vertices := #[b, a, a + offset, b + offset] }

@[expose] def rhombiTriangleAt (vertexIndex : Nat) : PeriodicTile 3 :=
  let current := rhombiHexVertices.getD vertexIndex PointQ.zero
  let previous := rhombiHexVertices.getD ((vertexIndex + 5) % 6) PointQ.zero
  let next := rhombiHexVertices.getD ((vertexIndex + 1) % 6) PointQ.zero
  let previousOffset := PointQ.rotateClockwise (current - previous)
  let nextOffset := PointQ.rotateClockwise (next - current)
  { sides := 3,
    vertices := #[current, current + previousOffset, current + nextOffset] }

@[expose] def rhombitrihexagonalSpec : PeriodicSpec 3 where
  latticeU := ⟨⟨3, 1⟩, ⟨1, 1⟩⟩
  latticeV := ⟨⟨-3, -1⟩, ⟨1, 1⟩⟩
  cellTiles := #[
    { sides := 6, vertices := rhombiHexVertices },
    rhombiSquareOn (rhombiHexVertices.getD 0 PointQ.zero) (rhombiHexVertices.getD 1 PointQ.zero),
    rhombiSquareOn (rhombiHexVertices.getD 2 PointQ.zero) (rhombiHexVertices.getD 3 PointQ.zero),
    rhombiSquareOn (rhombiHexVertices.getD 4 PointQ.zero) (rhombiHexVertices.getD 5 PointQ.zero),
    rhombiTriangleAt 0,
    rhombiTriangleAt 1
  ]
  edgeLengthSq := ⟨4, 0⟩
  expectedInteriorDot
    | 3 => some ⟨2, 0⟩
    | 4 => some ⟨0, 0⟩
    | 6 => some ⟨-2, 0⟩
    | _ => none

theorem rhombitrihexagonal_cell_regular :
    rhombitrihexagonalSpec.cellTiles.toList.all rhombitrihexagonalSpec.tileIsRegular = true := by
  rfl

theorem rhombitrihexagonal_all_base_edges_match :
    rhombitrihexagonalSpec.allBaseEdgesMatchDistinct = true := by
  rfl

/-- Every edge of every tile in every cell {lit}`(i, j) ∈ ℤ × ℤ` of the infinite
3.4.6.4 rhombitrihexagonal tiling has a distinct reversed-edge partner. -/
theorem rhombitrihexagonal_infinite_lattice_edge_partners :
    rhombitrihexagonalSpec.InfiniteEdgeMatched :=
  rhombitrihexagonalSpec.infinite_lattice_edge_partners
    rhombitrihexagonal_all_base_edges_match


end Tessella.Exact
