module

public import TessellaNative.Entry
public import TessellaProofs.Runtime.P1Provenance
public import TessellaProofs.Penrose.P1

/-!
# Exact geometry at the P1 native entry point

This connects the successful export to the exact outlines passed to `render`.
It does not prove Float viewport pruning, patch coverage, or non-overlap.
-/

public section

namespace TessellaNative

theorem p1_plan_int64_safe (edge : Float) (depth : UInt32)
    (minX minY maxX maxY radius : Float) (tiles : Array TessellaExact.P1.PatchTile)
    (h : p1Plan edge depth minX minY maxX maxY = some (radius, tiles)) :
    ∀ tile ∈ tiles, TessellaExact.P2.CoordinateBound (2 ^ 63 - 1) tile.center ∧
      ∀ point ∈ (TessellaExact.P1.outline tile TessellaExact.Zeta10.one).toList,
        TessellaExact.P2.CoordinateBound (2 ^ 63 - 1) point := by
  unfold p1Plan at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · simp only [bind, Bind.bind, Option.bind] at h
      split at h
      · contradiction
      · rename_i _ _ _ _ output hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact TessellaExact.P1.generate_int64_safe _ _ _ _ _ hg

theorem p1_export_renders_exact_outlines
    (edge : Float) (depth : UInt32) (minX minY maxX maxY : Float)
    (result : FloatArray)
    (h : tessellaPenroseP1 edge depth minX minY maxX maxY = some result) :
    ∃ radius tiles, p1Plan edge depth minX minY maxX maxY = some (radius, tiles) ∧
      TessellaExact.P1.render radius tiles = some result ∧
      (∀ tile ∈ tiles, ∀ i : Fin (TessellaExact.P1.baseOutline tile.kind).size,
        let vertices := TessellaExact.P1.outline tile TessellaExact.Zeta10.one
        Complex.normSq (TessellaExact.Zeta10.toComplexHom
          vertices[(i.val + 1) % vertices.size]! -
          TessellaExact.Zeta10.toComplexHom vertices[i.val]!) =
            4 * TessellaExact.P1.p1EdgeLengthSq) ∧
      ∀ tile ∈ tiles.toList, ∀ point ∈ (TessellaExact.P1.outline tile
        TessellaExact.Zeta10.one).toList, TessellaExact.P1.safePoint point = true := by
  cases hp : p1Plan edge depth minX minY maxX maxY with
  | none => simp [tessellaPenroseP1, hp] at h
  | some value =>
    rcases value with ⟨radius, tiles⟩
    have hr : TessellaExact.P1.render radius tiles = some result := by
      simpa [tessellaPenroseP1, hp] using h
    refine ⟨radius, tiles, rfl, hr, ?_, TessellaExact.P1.render_points_safe radius tiles result hr⟩
    · intro tile _ i
      exact TessellaExact.P1.outline_edge_normSq tile i

/-- A successful export renders generated tiles with signed-64-bit exact coordinates. -/
theorem p1_export_int64_safe (edge : Float) (depth : UInt32) (minX minY maxX maxY : Float)
    (result : FloatArray) (h : tessellaPenroseP1 edge depth minX minY maxX maxY = some result) :
    ∃ radius tiles, p1Plan edge depth minX minY maxX maxY = some (radius, tiles) ∧
      TessellaExact.P1.render radius tiles = some result ∧
      ∀ tile ∈ tiles, TessellaExact.P2.CoordinateBound (2 ^ 63 - 1) tile.center ∧
        ∀ point ∈ (TessellaExact.P1.outline tile TessellaExact.Zeta10.one).toList,
          TessellaExact.P2.CoordinateBound (2 ^ 63 - 1) point := by
  obtain ⟨radius, tiles, hp, hr, _, _⟩ :=
    p1_export_renders_exact_outlines edge depth minX minY maxX maxY result h
  exact ⟨radius, tiles, hp, hr, p1_plan_int64_safe edge depth minX minY maxX maxY radius tiles hp⟩

end TessellaNative
