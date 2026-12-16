module

public import Tessella.Native.Entry
public import Tessella.Proofs.Core.Algebra.Zeta8

/-!
# Exact geometry of the native multigrid tiles

The generator stores the base and ordered directions rather than arbitrary
vertices. This proves the geometry of each exact tile passed to the renderer,
not the correctness of floating-point grid selection or global coverage.
-/

public section

namespace Tessella.Native.AmmannBeenker

open Tessella.Exact Tessella.Exact.AmmannBeenker Tessella.Native

theorem tile_unit_edges_and_pos_area (tile : Tile) :
    let v0 := Zeta8.toComplexHom tile.vertices[0]!
    let v1 := Zeta8.toComplexHom tile.vertices[1]!
    let v2 := Zeta8.toComplexHom tile.vertices[2]!
    let v3 := Zeta8.toComplexHom tile.vertices[3]!
    Complex.normSq (v1 - v0) = 1 ∧
    Complex.normSq (v2 - v1) = 1 ∧
    Complex.normSq (v3 - v2) = 1 ∧
    Complex.normSq (v0 - v3) = 1 ∧
    0 < Tessella.Proofs.signedArea v0 v1 v3 := by
  simpa [Tile.vertices, Zeta8.ammannTile] using
    Zeta8.ammannTile_unit_edges_and_pos_area tile.base tile.k tile.l tile.ordered tile.upper

/-- A successful native export renders exactly the array of tiles produced by
the guarded generator; each of those exact tiles has the proved geometry. -/
theorem native_renders_generated_tiles
    (minX minY maxX maxY size : Float) (result : FloatArray)
    (h : tessellaAmmannBeenker minX minY maxX maxY size = some result) :
    ∃ tiles, generate minX minY maxX maxY size Tessella.Native.maxAmmannCandidates
        Tessella.Native.maxAmmannTiles = some tiles ∧
      render size tiles = some result ∧
      ∀ tile ∈ tiles,
        let v0 := Zeta8.toComplexHom tile.vertices[0]!
        let v1 := Zeta8.toComplexHom tile.vertices[1]!
        let v2 := Zeta8.toComplexHom tile.vertices[2]!
        let v3 := Zeta8.toComplexHom tile.vertices[3]!
        Complex.normSq (v1 - v0) = 1 ∧
        Complex.normSq (v2 - v1) = 1 ∧
        Complex.normSq (v3 - v2) = 1 ∧
        Complex.normSq (v0 - v3) = 1 ∧
        0 < Tessella.Proofs.signedArea v0 v1 v3 := by
  cases hg : generate minX minY maxX maxY size Tessella.Native.maxAmmannCandidates
      Tessella.Native.maxAmmannTiles with
  | none => simp [tessellaAmmannBeenker, hg] at h
  | some tiles =>
    refine ⟨tiles, rfl, ?_, ?_⟩
    · simpa [tessellaAmmannBeenker, hg] using h
    · intro tile _
      exact tile_unit_edges_and_pos_area tile

end Tessella.Native.AmmannBeenker
