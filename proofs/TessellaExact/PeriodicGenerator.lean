module

public import TessellaExact.PeriodicTilings
public import TessellaExact.Rhombitrihexagonal

/-!
# Exact periodic generator data

The exact periodic cells and reusable integer safety predicates are separated
from viewport enumeration and Float transforms in `TessellaNative.PeriodicGenerator`.
-/

public section

namespace TessellaExact.PeriodicGenerator

/-- The pointy hexagon orientation is a quarter turn of the flat orientation.
The operation is polymorphic so the generator and shader expression builder
use the same transform. -/
@[expose] def hexOrient {α : Type} (neg : α → α) (pointy : Bool) (x y : α) : α × α :=
  if pointy then (neg y, x) else (x, y)

@[expose] def fitsInt64 (value : Int) : Bool :=
  Int64.minValue.toInt ≤ value && value ≤ Int64.maxValue.toInt

@[expose] def pointFitsInt64 {d : Int} (point : PointQ d) : Bool :=
  fitsInt64 point.x.a && fitsInt64 point.x.b &&
    fitsInt64 point.y.a && fitsInt64 point.y.b

def tileKind (tiling tile sides : Nat) : Nat :=
  match tiling with
  | 0 | 2 => 0
  | 1 | 3 => tile
  | 4 | 5 | 7 => if tile == 0 then 0 else 1
  | 6 => if sides == 6 then 1 else 0
  | 8 => if sides == 4 then 0 else 1
  | 10 => if sides == 6 then 0 else if sides == 4 then 1 else 2
  | _ => if sides == 6 then 0 else if sides == 4 then 1 else 2

/-- Operations used by the parameterized cut-square cell. -/
structure CutSquareOps (α : Type) where
  zero : α
  two : α
  sqrtTwo : α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  neg : α → α

/-- Cut-square parameters and vertices, shared by the CPU and shader emitters. -/
@[expose] def cutSquareCell {α : Type} (op : CutSquareOps α) (size level : α) :
    α × α × Array (Nat × Array (α × α)) :=
  let a := op.mul size op.two
  let c := op.mul level (op.div a (op.add op.two op.sqrtTwo))
  let octagon := #[(c, op.zero), (op.sub a c, op.zero), (a, c), (a, op.sub a c),
    (op.sub a c, a), (c, a), (op.zero, op.sub a c), (op.zero, c)]
  let diamond := #[(c, op.zero), (op.zero, c), (op.neg c, op.zero), (op.zero, op.neg c)]
  (a, c, #[(0, octagon), (1, diamond)])

end TessellaExact.PeriodicGenerator
