module

public import Tessella.Exact.Algebra.Zeta8

/-!
# Exact Ammann–Beenker tile data

Each dual tile is stored exactly as a base in {lit}`ℤ[ζ₈]` and two ordered grid
directions. The Float-based multigrid and viewport generator lives in
`TessellaNative.AmmannBeenker`.
-/

public section

namespace Tessella.Exact.AmmannBeenker

structure Tile where
  base : Zeta8
  k : Nat
  l : Nat
  ordered : k < l
  upper : l < 4

@[expose] def Tile.vertices (tile : Tile) : Array Zeta8 :=
  Zeta8.ammannTile tile.base tile.k tile.l

def Tile.kind (tile : Tile) : Nat :=
  if tile.l - tile.k == 2 then 0 else 1

end Tessella.Exact.AmmannBeenker
