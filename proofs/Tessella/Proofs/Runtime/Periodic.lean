module

public import Tessella.Native.Entry

/-!
# Periodic native guards

The window cap and the integer checks used immediately before fixed-width
conversion are proved here. These statements do not prove that the window
covers every tile intersecting a viewport or that Float arithmetic is exact.
-/

public section

namespace Tessella.Native.PeriodicGenerator

open Tessella.Exact Tessella.Exact.PeriodicGenerator Tessella.Native

theorem rejects_nonfinite_inputs (tiling variant : Nat)
    (param minX minY maxX maxY size : Float) (maxCells : Nat)
    (h : [param, minX, minY, maxX, maxY, size].all Float.isFinite = false) :
    generate tiling variant param minX minY maxX maxY size maxCells = none := by
  simp [generate, h]

theorem fitsInt64_sound (value : Int) (h : fitsInt64 value = true) :
    Int64.minValue.toInt ≤ value ∧ value ≤ Int64.maxValue.toInt := by
  simpa [fitsInt64, Bool.and_eq_true] using h

theorem pointFitsInt64_sound {d : Int} (point : PointQ d)
    (h : pointFitsInt64 point = true) :
    (Int64.minValue.toInt ≤ point.x.a ∧ point.x.a ≤ Int64.maxValue.toInt) ∧
    (Int64.minValue.toInt ≤ point.x.b ∧ point.x.b ≤ Int64.maxValue.toInt) ∧
    (Int64.minValue.toInt ≤ point.y.a ∧ point.y.a ≤ Int64.maxValue.toInt) ∧
    (Int64.minValue.toInt ≤ point.y.b ∧ point.y.b ≤ Int64.maxValue.toInt) := by
  simp only [pointFitsInt64, Bool.and_eq_true] at h
  exact ⟨fitsInt64_sound _ h.1.1.1, fitsInt64_sound _ h.1.1.2,
    fitsInt64_sound _ h.1.2, fitsInt64_sound _ h.2⟩

theorem native_window_count_le
    (ux uy vx vy minX minY maxX maxY reach : Float)
    (maxCells : Nat)
    (window : PeriodicSpec.CellWindow)
    (h : PeriodicLattice.boundsWindowFloat ux uy vx vy minX minY maxX maxY reach
      maxCells = some window) :
    window.count ≤ maxCells :=
  PeriodicLattice.boundsWindowFloat_count_le _ _ _ _ _ _ _ _ _ _ _ h

end Tessella.Native.PeriodicGenerator
