module

public import Tessella.Proofs.Runtime.AmmannBeenker.Multigrid
public import Tessella.Proofs.Tilings.AmmannBeenker.Geometry


/-!
# Tessella.Proofs.Runtime.AmmannBeenker.Window

* **Assurance tier:** Runtime correspondence.
* **Proof boundary:** Connects native {name}`Float`-guarded execution or integer bounds to the exact model; does not verify full viewport coverage or floating-point rounding.
-/

public section

namespace Tessella.Native.AmmannBeenkerWindow

open Tessella.Exact Tessella.Exact.AmmannBeenkerWindow Tessella.Native

/-- A successful window export renders the generated exact tiles, each with
unit edges and positive signed area before conversion to floating point. -/
theorem native_renders_generated_tiles
    (minX minY maxX maxY size : Float) (s0 s1 s2 s3 : Int32) (result : FloatArray)
    (h : tessellaAmmannBeenkerWindow minX minY maxX maxY size s0 s1 s2 s3 = some result) :
    ∃ tiles, generate minX minY maxX maxY size ⟨s0.toInt, s1.toInt, s2.toInt, s3.toInt⟩
        Tessella.Native.maxAmmannWindowCandidates Tessella.Native.maxAmmannTiles = some tiles ∧
      Tessella.Native.AmmannBeenker.render size tiles = some result ∧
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
  cases hg : generate minX minY maxX maxY size ⟨s0.toInt, s1.toInt, s2.toInt, s3.toInt⟩
      Tessella.Native.maxAmmannWindowCandidates Tessella.Native.maxAmmannTiles with
  | none => simp [tessellaAmmannBeenkerWindow, hg] at h
  | some tiles =>
    refine ⟨tiles, rfl, ?_, ?_⟩
    · simpa [tessellaAmmannBeenkerWindow, hg] using h
    · intro tile _
      exact Tessella.Native.AmmannBeenker.tile_unit_edges_and_pos_area tile

/-- A successful native export renders precisely the accepted faces in the
integer query box selected by the viewport calculation. -/
theorem native_renders_accepted_faces
    (minX minY maxX maxY size : Float) (s0 s1 s2 s3 : Int32) (result : FloatArray)
    (h : tessellaAmmannBeenkerWindow minX minY maxX maxY size s0 s1 s2 s3 = some result) :
    let shift : Zeta8 := ⟨s0.toInt, s1.toInt, s2.toInt, s3.toInt⟩
    ∃ query tiles,
      viewportQuery minX minY maxX maxY size shift = some query ∧
      generateBox query shift Tessella.Native.maxAmmannWindowCandidates
        Tessella.Native.maxAmmannTiles = some tiles ∧
      Tessella.Native.AmmannBeenker.render size tiles = some result ∧
      ∀ tile, tile ∈ tiles ↔
        query.minA ≤ tile.base.c1 - tile.base.c3 ∧
        tile.base.c1 - tile.base.c3 ≤ query.maxA ∧
        query.minB ≤ tile.base.c1 + tile.base.c3 ∧
        tile.base.c1 + tile.base.c3 ≤ query.maxB ∧
        faceAccepted tile.base shift tile.k tile.l = true := by
  dsimp only
  obtain ⟨tiles, hg, hr, _⟩ :=
    native_renders_generated_tiles minX minY maxX maxY size s0 s1 s2 s3 result h
  cases hq : viewportQuery minX minY maxX maxY size ⟨s0.toInt, s1.toInt, s2.toInt, s3.toInt⟩ with
  | none => simp [generate, hq] at hg
  | some query =>
    have hb : generateBox query ⟨s0.toInt, s1.toInt, s2.toInt, s3.toInt⟩
        Tessella.Native.maxAmmannWindowCandidates Tessella.Native.maxAmmannTiles = some tiles := by
      simpa [generate, hq] using hg
    exact ⟨query, tiles, rfl, hb, hr, fun tile => mem_generateBox_iff _ _ _ _ _ hb tile⟩

end Tessella.Native.AmmannBeenkerWindow
