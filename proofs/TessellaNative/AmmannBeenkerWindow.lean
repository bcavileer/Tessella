module

public import TessellaExact.AmmannBeenkerWindow
public import TessellaNative.AmmannBeenker
public import TessellaNative.FloatOf
public import TessellaNative.Zeta8

public section

namespace TessellaExact.AmmannBeenkerWindow

/-- Conservative lattice query for tiles intersecting the requested viewport. -/
def viewportQuery (minX minY maxX maxY size : Float) (shift : Zeta8) : Option Query := do
  if ![minX, minY, maxX, maxY, size].all Float.isFinite ||
      size <= 0.0 || maxX < minX || maxY < minY ||
      ![shift.c0, shift.c1, shift.c2, shift.c3].all
        (fun s => decide (-2000000000 ≤ s ∧ s ≤ 2000000000)) then none else
  let r := Zeta8.invSqrtTwo
  let sx := (floatOfInt shift.c0 -
    (floatOfInt shift.c1 - floatOfInt shift.c3) * r) / 10000.0
  let sy := (floatOfInt shift.c2 -
    (floatOfInt shift.c1 + floatOfInt shift.c3) * r) / 10000.0
  let loA := (minX / size + sx) * r - 4.0
  let hiA := (maxX / size + sx) * r + 4.0
  let loB := (minY / size + sy) * r - 4.0
  let hiB := (maxY / size + sy) * r + 4.0
  if ![loA, hiA, loB, hiB].all AmmannBeenker.safeGridIndex then none else
  some ⟨loA.floor.toInt64.toInt, hiA.ceil.toInt64.toInt,
    loB.floor.toInt64.toInt, hiB.ceil.toInt64.toInt⟩

@[expose] def generate (minX minY maxX maxY size : Float) (shift : Zeta8)
    (maxCandidates maxTiles : Nat) : Option (Array AmmannBeenker.Tile) := do
  let query ← viewportQuery minX minY maxX maxY size shift
  generateBox query shift maxCandidates maxTiles

end TessellaExact.AmmannBeenkerWindow
