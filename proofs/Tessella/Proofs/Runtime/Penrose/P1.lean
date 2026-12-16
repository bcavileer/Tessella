module

public import Tessella.Native.Entry
public import Tessella.Proofs.Runtime.Penrose.P1Provenance
public import Tessella.Proofs.Tilings.Penrose.P1.Bounds

/-!
# Exact geometry at the P1 native entry point

This connects the successful export to the exact outlines passed to {lit}`render`.
It does not prove Float viewport pruning, patch coverage, or non-overlap.
-/

public section

namespace Tessella.Native

theorem p1_plan_int64_safe (edge : Float) (depth : UInt32)
    (minX minY maxX maxY radius : Float) (tiles : Array Tessella.Exact.P1.PatchTile)
    (h : p1Plan edge depth minX minY maxX maxY = some (radius, tiles)) :
    ∀ tile ∈ tiles, Tessella.Exact.P2.CoordinateBound (2 ^ 63 - 1) tile.center ∧
      ∀ point ∈ (Tessella.Exact.P1.outline tile Tessella.Exact.Zeta10.one).toList,
        Tessella.Exact.P2.CoordinateBound (2 ^ 63 - 1) point := by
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
        exact Tessella.Exact.P1.generate_int64_safe _ _ _ _ _ hg

theorem p1_export_renders_exact_outlines
    (edge : Float) (depth : UInt32) (minX minY maxX maxY : Float)
    (result : FloatArray)
    (h : tessellaPenroseP1 edge depth minX minY maxX maxY = some result) :
    ∃ radius tiles, p1Plan edge depth minX minY maxX maxY = some (radius, tiles) ∧
      Tessella.Native.P1.render radius tiles = some result ∧
      (∀ tile ∈ tiles, ∀ i : Fin (Tessella.Exact.P1.baseOutline tile.kind).size,
        let vertices := Tessella.Exact.P1.outline tile Tessella.Exact.Zeta10.one
        Complex.normSq (Tessella.Exact.Zeta10.toComplexHom
          vertices[(i.val + 1) % vertices.size]! -
          Tessella.Exact.Zeta10.toComplexHom vertices[i.val]!) =
            4 * Tessella.Exact.P1.p1EdgeLengthSq) ∧
      ∀ tile ∈ tiles.toList, ∀ point ∈ (Tessella.Exact.P1.outline tile
        Tessella.Exact.Zeta10.one).toList, Tessella.Exact.P1.safePoint point = true := by
  cases hp : p1Plan edge depth minX minY maxX maxY with
  | none => simp [tessellaPenroseP1, hp] at h
  | some value =>
    rcases value with ⟨radius, tiles⟩
    have hr : Tessella.Native.P1.render radius tiles = some result := by
      simpa [tessellaPenroseP1, hp] using h
    refine ⟨radius, tiles, rfl, hr, ?_, Tessella.Exact.P1.render_points_safe radius tiles result hr⟩
    · intro tile _ i
      exact Tessella.Exact.P1.outline_edge_normSq tile i

/-- A successful export renders generated tiles with signed-64-bit exact coordinates. -/
theorem p1_export_int64_safe (edge : Float) (depth : UInt32) (minX minY maxX maxY : Float)
    (result : FloatArray) (h : tessellaPenroseP1 edge depth minX minY maxX maxY = some result) :
    ∃ radius tiles, p1Plan edge depth minX minY maxX maxY = some (radius, tiles) ∧
      Tessella.Native.P1.render radius tiles = some result ∧
      ∀ tile ∈ tiles, Tessella.Exact.P2.CoordinateBound (2 ^ 63 - 1) tile.center ∧
        ∀ point ∈ (Tessella.Exact.P1.outline tile Tessella.Exact.Zeta10.one).toList,
          Tessella.Exact.P2.CoordinateBound (2 ^ 63 - 1) point := by
  obtain ⟨radius, tiles, hp, hr, _, _⟩ :=
    p1_export_renders_exact_outlines edge depth minX minY maxX maxY result h
  exact ⟨radius, tiles, hp, hr, p1_plan_int64_safe edge depth minX minY maxX maxY radius tiles hp⟩

end Tessella.Native
