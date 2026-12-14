module

public import TessellaExact.Zeta8

/-!
# Ammann–Beenker multigrid generator

Grid intersections and line selection use floating point. Each selected dual
tile is stored exactly as a base in `ℤ[ζ₈]` and two ordered grid directions.
The guards reject unsafe indices, excessive work and ambiguous line selections.
-/

public section

namespace TessellaExact.AmmannBeenker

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

structure Bounds where
  minX : Float
  minY : Float
  maxX : Float
  maxY : Float

structure LineRange where
  first : Int
  last : Int

def LineRange.count (r : LineRange) : Nat :=
  if r.last < r.first then 0 else Int.toNat (r.last - r.first) + 1

def maxGridIndex : Float := 100000000.0

def safeGridIndex (x : Float) : Bool :=
  x.isFinite && -maxGridIndex <= x && x <= maxGridIndex

def directions : Array (Float × Float) := Id.run do
  let mut dirs := #[]
  for k in [0:4] do
    let theta := floatOfNat k * 3.141592653589793 / 4.0
    dirs := dirs.push (Float.cos theta, Float.sin theta)
  return dirs

def offsets : Array Float := #[0.1801, 0.2204, 0.3403, 0.2602]

def lineRanges (box : Bounds) : Option (Array LineRange) := Id.run do
  let corners := #[(box.minX, box.minY), (box.maxX, box.minY),
    (box.maxX, box.maxY), (box.minX, box.maxY)]
  let mut ranges := #[]
  for k in [0:4] do
    let (ex, ey) := directions[k]!
    let mut lo := 1.0 / 0.0
    let mut hi := -1.0 / 0.0
    for (x, y) in corners do
      let value := x * ex + y * ey - offsets[k]!
      if !safeGridIndex value then return none
      lo := min lo value
      hi := max hi value
    ranges := ranges.push ⟨lo.floor.toInt64.toInt - 1, hi.ceil.toInt64.toInt + 1⟩
  return some ranges

/-- Generate a bounded set of exact tiles. The candidate cap is checked before
enumeration and the tile cap before each insertion. -/
def generate (minX minY maxX maxY size : Float) (maxCandidates maxTiles : Nat) :
    Option (Array Tile) := Id.run do
  if ![minX, minY, maxX, maxY, size].all Float.isFinite ||
      size <= 0.0 || maxX < minX || maxY < minY then return none
  let scale := 2.0 * size
  if !scale.isFinite || scale <= 0.0 then return none
  let box : Bounds := ⟨minX / scale - 2.0, minY / scale - 2.0,
    maxX / scale + 2.0, maxY / scale + 2.0⟩
  if ![box.minX, box.minY, box.maxX, box.maxY].all Float.isFinite then return none
  let some ranges := lineRanges box | return none
  let mut candidates := 0
  for k in [0:4] do
    for l in [k + 1:4] do
      let some rk := ranges[k]? | return none
      let some rl := ranges[l]? | return none
      candidates := candidates + rk.count * rl.count
  if maxCandidates < candidates then return none
  let mut tiles := #[]
  for k in [0:4] do
    for l in [k + 1:4] do
      if h : k < l ∧ l < 4 then
        let (ekx, eky) := directions[k]!
        let (elx, ely) := directions[l]!
        let det := ekx * ely - eky * elx
        let some rk := ranges[k]? | return none
        let some rl := ranges[l]? | return none
        for ni in [0:rk.count] do
          let n := rk.first + Int.ofNat ni
          for mi in [0:rl.count] do
            let m := rl.first + Int.ofNat mi
            let nk := floatOfInt n + offsets[k]!
            let ml := floatOfInt m + offsets[l]!
            let x := (nk * ely - ml * eky) / det
            let y := (ml * ekx - nk * elx) / det
            if !x.isFinite || !y.isFinite then return none
            if x < box.minX || box.maxX < x || y < box.minY || box.maxY < y then
              continue
            let mut coeffs : Array Int := #[0, 0, 0, 0]
            coeffs := coeffs.set! k n
            coeffs := coeffs.set! l m
            for j in [0:4] do
              if j != k && j != l then
                let (ejx, ejy) := directions[j]!
                let v := x * ejx + y * ejy - offsets[j]!
                if !safeGridIndex v then return none
                let nearest := v.floor
                -- This Float guard can reject distant viewports near pan magnitude 1e9.
                -- It is not a certified error bound; cut-and-project avoids this selection guard.
                let margin := max 1.0 (max x.abs y.abs) * 1.0e-12
                if v - nearest < margin || nearest + 1.0 - v < margin then return none
                coeffs := coeffs.set! j v.ceil.toInt64.toInt
            if maxTiles ≤ tiles.size then return none
            tiles := tiles.push ⟨⟨coeffs[0]!, coeffs[1]!, coeffs[2]!, coeffs[3]!⟩,
              k, l, h.1, h.2⟩
      else
        return none
  return some tiles

/-- Convert exact vertices to the host's flat tile format. -/
def render (size : Float) (tiles : Array Tile) : Option FloatArray := Id.run do
  let mut result := FloatArray.emptyWithCapacity 0
  for tile in tiles do
    result := result.push (floatOfNat tile.kind)
    result := result.push (floatOfNat 4)
    for vertex in tile.vertices do
      let x := size * vertex.toFloatRe
      let y := size * vertex.toFloatIm
      if !x.isFinite || !y.isFinite then return none
      result := result.push x
      result := result.push y
  return some result

end TessellaExact.AmmannBeenker
