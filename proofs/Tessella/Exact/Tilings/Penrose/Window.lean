module

public import Tessella.Exact.Algebra.Zeta10
public import Tessella.Exact.Tilings.Periodic.Cover

/-!
# Exact five-dimensional Penrose window

Lattice points retain all five coordinates: projection into {lit}`Zeta10` alone
would lose the diagonal layer. Facet normals are scaled by `2 / sin(2π/5)`,
so every coefficient belongs to `ℤ[√5]`.
-/

public section

namespace Tessella.Exact.PenroseWindow

structure Grid5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  deriving DecidableEq, Repr

@[expose] def Grid5.get (n : Grid5) (j : Fin 5) : Int :=
  match j.val with
  | 0 => n.c0
  | 1 => n.c1
  | 2 => n.c2
  | 3 => n.c3
  | _ => n.c4

instance : CoeFun Grid5 (fun _ => Fin 5 → Int) := ⟨Grid5.get⟩

@[expose] def Grid5.ofFn (f : Fin 5 → Int) : Grid5 :=
  ⟨f 0, f 1, f 2, f 3, f 4⟩

abbrev Q5 := QuadraticInt 5

@[expose] def gridAdd (n m : Grid5) : Grid5 := Grid5.ofFn fun j => n j + m j

@[expose] def gridStep (k : Fin 5) : Grid5 :=
  Grid5.ofFn fun j => if j = k then 1 else 0

@[expose] def layer (n : Grid5) : Int :=
  n 0 + n 1 + n 2 + n 3 + n 4

@[expose] def pageStep (k : Fin 5) : Zeta10 :=
  Zeta10.pow Zeta10.zeta (2 * k.val)

@[expose] def project (n : Grid5) : Zeta10 :=
  (List.finRange 5).foldl
    (fun p j => Zeta10.add p (Zeta10.scale (pageStep j) (n j))) Zeta10.zero

/-- Twice the sine ratio `sin(2πk/5) / sin(2π/5)`. -/
@[expose] def sineRatio (k : Nat) : Q5 :=
  match k % 5 with
  | 0 => ⟨0, 0⟩
  | 1 => ⟨2, 0⟩
  | 2 => ⟨-1, 1⟩
  | 3 => ⟨1, -1⟩
  | _ => ⟨-2, 0⟩

/-- Normal of the hidden generators indexed by {lit}`a,b`, applied to generator {name}`j`. -/
@[expose] def facetCoefficient (a b j : Fin 5) : Q5 :=
  QuadraticInt.add (QuadraticInt.sub (sineRatio (2 * (b.val + 5 - j.val)))
    (sineRatio (2 * (a.val + 5 - j.val))))
    (sineRatio (2 * (a.val + 5 - b.val)))

@[expose] def facetDot (a b : Fin 5) (n : Grid5) : Q5 :=
  (List.finRange 5).foldl
    (fun s j => QuadraticInt.add s (QuadraticInt.scale (facetCoefficient a b j) (n j)))
    QuadraticInt.zero

@[expose] def facetLower (a b : Fin 5) : Q5 :=
  (List.finRange 5).foldl (fun s j =>
    let c := facetCoefficient a b j
    if c.isNonneg then s else QuadraticInt.add s c) QuadraticInt.zero

@[expose] def facetUpper (a b : Fin 5) : Q5 :=
  (List.finRange 5).foldl (fun s j =>
    let c := facetCoefficient a b j
    if c.isNonneg then QuadraticInt.add s c else s) QuadraticInt.zero

/-- A transverse push that preserves the classic zero-sum shift hyperplane. -/
@[expose] def tieDirection : Grid5 := ⟨1, 10, 100, 1000, -1111⟩

@[expose] def facePairs : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
    (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

@[expose] def shifted (n shift : Grid5) : Grid5 :=
  Grid5.ofFn fun j => 10000 * n j + shift j

@[expose] def positiveWithTie (margin derivative : Q5) : Bool :=
  if margin.a == 0 && margin.b == 0 then derivative.isPos else margin.isPos

@[expose] def marginPairs (n shift : Grid5) : List (Q5 × Q5) :=
  facePairs.flatMap fun (a, b) =>
    let value := facetDot a b (shifted n shift)
    let derivative := facetDot a b tieDirection
    [(QuadraticInt.sub value (QuadraticInt.scale (facetLower a b) 10000), derivative),
      (QuadraticInt.sub (QuadraticInt.scale (facetUpper a b) 10000) value,
        QuadraticInt.neg derivative)]

@[expose] def accepted (n shift : Grid5) : Bool :=
  (marginPairs n shift).all fun p => positiveWithTie p.1 p.2

@[expose] def faceAccepted (base shift : Grid5) (k l : Fin 5) : Bool :=
  accepted base shift &&
    accepted (gridAdd base (gridStep k)) shift &&
    accepted (gridAdd base (gridStep l)) shift &&
    accepted (gridAdd (gridAdd base (gridStep k)) (gridStep l)) shift

structure Tile where
  base : Grid5
  k : Fin 5
  l : Fin 5
  ordered : k < l
  deriving DecidableEq

/-- Counterclockwise vertices, including pairs whose raw determinant is negative. -/
@[expose] def Tile.vertices (tile : Tile) : Array Zeta10 :=
  let p := project tile.base
  let e := pageStep tile.k
  let f := pageStep tile.l
  if 2 * (tile.l.val - tile.k.val) < 5 then
    #[p, Zeta10.add p e, Zeta10.add (Zeta10.add p e) f, Zeta10.add p f]
  else
    #[p, Zeta10.add p f, Zeta10.add (Zeta10.add p e) f, Zeta10.add p e]

@[expose] def tilesAt (base : Grid5) : List Tile :=
  [⟨base, 0, 1, by decide⟩, ⟨base, 0, 2, by decide⟩,
    ⟨base, 0, 3, by decide⟩, ⟨base, 0, 4, by decide⟩,
    ⟨base, 1, 2, by decide⟩, ⟨base, 1, 3, by decide⟩,
    ⟨base, 1, 4, by decide⟩, ⟨base, 2, 3, by decide⟩,
    ⟨base, 2, 4, by decide⟩, ⟨base, 3, 4, by decide⟩]

structure Query where
  min : Grid5
  max : Grid5

@[expose] def Query.valid (q : Query) : Bool :=
  (List.finRange 5).all fun j => decide (q.min j ≤ q.max j)

@[expose] def coordinateRange (lo hi : Int) : List Int :=
  (List.range (Int.toNat (hi - lo) + 1)).map fun i => lo + Int.ofNat i

@[expose] def Query.candidateCount (q : Query) : Nat :=
  (List.finRange 5).foldl
    (fun count j => count * (Int.toNat (q.max j - q.min j) + 1)) 1

@[expose] def boxPoints (q : Query) : List Grid5 :=
  (coordinateRange (q.min 0) (q.max 0)).flatMap fun a =>
  (coordinateRange (q.min 1) (q.max 1)).flatMap fun b =>
  (coordinateRange (q.min 2) (q.max 2)).flatMap fun c =>
  (coordinateRange (q.min 3) (q.max 3)).flatMap fun d =>
  (coordinateRange (q.min 4) (q.max 4)).map fun e => ⟨a, b, c, d, e⟩

/-- Exact integer-box enumeration; {name}`none` reports invalid queries or exceeded caps. -/
@[expose] def generateBox (query : Query) (shift : Grid5)
    (maxCandidates maxTiles : Nat) : Option (Array Tile) :=
  if !query.valid || maxCandidates < query.candidateCount then none
  else
    let tiles := (boxPoints query).flatMap fun base =>
      (tilesAt base).filter fun t => faceAccepted t.base shift t.k t.l
    if maxTiles < tiles.length then none else some tiles.toArray

end Tessella.Exact.PenroseWindow
