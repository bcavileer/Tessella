module

public import Tessella.Exact.Tilings.Periodic.Lattice
public import Tessella.Native.FloatUtil


/-!
# Tessella.Native.Tilings.Periodic.Lattice

* **Assurance tier:** Runtime / native boundary (Mathlib-free, allows {name}`Float`).
* **Proof boundary:** Host-facing {name}`Float` conversion, viewport guards, or C export; exact mathematical properties are proved in {lit}`Tessella.Proofs`.
-/

public section

namespace Tessella.Native.PeriodicLattice

open Tessella.Exact Tessella.Exact.PeriodicSpec Tessella.Native

/-- Limit checked before converting a lattice coordinate from {name}`Float` to
{name}`Int64`; it leaves room for floor, ceiling, and the extra cell of padding. -/
def maxWindowIndex : Float := floatOfNat 1000000000000

def safeWindowIndex (value : Float) : Bool :=
  value.isFinite && -maxWindowIndex <= value && value <= maxWindowIndex

theorem safeWindowIndex_sound (value : Float) (h : safeWindowIndex value = true) :
    value.isFinite = true ∧ -maxWindowIndex ≤ value ∧ value ≤ maxWindowIndex := by
  simp only [safeWindowIndex, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def windowCorners (ux uy vx vy minX minY maxX maxY reach : Float) :
    Array (Float × Float) :=
  let det := ux * vy - uy * vx
  let latticeAt := fun (x y : Float) =>
    ((x * vy - y * vx) / det, (y * ux - x * uy) / det)
  #[latticeAt (minX - reach) (minY - reach),
    latticeAt (maxX + reach) (minY - reach),
    latticeAt (maxX + reach) (maxY + reach),
    latticeAt (minX - reach) (maxY + reach)]

/-- A guarded inclusive window for a Float-valued lattice basis. {name}`reach` must
bound the absolute x and y displacement of every tile vertex from its cell
origin. The caller must enforce that geometric condition for its own tiles.
Non-finite inputs, a singular basis, unsafe indices, and oversized windows are
rejected before generating any cells. -/
def boundsWindowFloat
    (ux uy vx vy minX minY maxX maxY reach : Float) (maxCells : Nat) :
    Option CellWindow := do
  if ![ux, uy, vx, vy, minX, minY, maxX, maxY, reach].all Float.isFinite ||
      maxX < minX || maxY < minY || reach < 0.0 then
    none
  else
    let det := ux * vy - uy * vx
    if !det.isFinite || det == 0.0 then
      none
    else
      let corners := windowCorners ux uy vx vy minX minY maxX maxY reach
      if !corners.all (fun p => safeWindowIndex p.1 && safeWindowIndex p.2) then
        none
      else
        let limits := corners.foldl (fun (limits : CellWindow) (point : Float × Float) =>
          { minI := min limits.minI point.1.floor.toInt64.toInt
            maxI := max limits.maxI point.1.ceil.toInt64.toInt
            minJ := min limits.minJ point.2.floor.toInt64.toInt
            maxJ := max limits.maxJ point.2.ceil.toInt64.toInt })
          ⟨Int64.maxValue.toInt, Int64.minValue.toInt,
           Int64.maxValue.toInt, Int64.minValue.toInt⟩
        let window : CellWindow :=
          ⟨limits.minI - 1, limits.maxI + 1, limits.minJ - 1, limits.maxJ + 1⟩
        limitWindow maxCells window

/-- A returned window never exceeds the caller's cell-count limit. -/
theorem boundsWindowFloat_count_le
    (ux uy vx vy minX minY maxX maxY reach : Float) (maxCells : Nat)
    (window : CellWindow)
    (h : boundsWindowFloat ux uy vx vy minX minY maxX maxY reach maxCells = some window) :
    window.count ≤ maxCells := by
  unfold boundsWindowFloat at h
  split at h
  · contradiction
  · try dsimp only at h
    split at h
    · contradiction
    · try dsimp only at h
      split at h
      · contradiction
      · exact limitWindow_count_le _ _ _ h

/-- A returned window has checked every coordinate before conversion. -/
theorem boundsWindowFloat_corners_safe
    (ux uy vx vy minX minY maxX maxY reach : Float) (maxCells : Nat)
    (window : CellWindow)
    (h : boundsWindowFloat ux uy vx vy minX minY maxX maxY reach maxCells = some window) :
    (windowCorners ux uy vx vy minX minY maxX maxY reach).all
      (fun p => safeWindowIndex p.1 && safeWindowIndex p.2) = true := by
  unfold boundsWindowFloat at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · contradiction
    · try dsimp only at h
      split at h
      · contradiction
      · rename_i hsafe
        cases hc : (windowCorners ux uy vx vy minX minY maxX maxY reach).all
            (fun p => safeWindowIndex p.1 && safeWindowIndex p.2) with
        | false => simp [hc] at hsafe
        | true => rfl

end Tessella.Native.PeriodicLattice
