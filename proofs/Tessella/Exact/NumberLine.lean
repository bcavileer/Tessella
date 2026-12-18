module

public import Std

@[expose] public section

namespace Tessella.Exact.NumberLine

def stepLimit : Nat := 12
def midpointDenominatorLimit : Nat := 8
def approximationCount : Nat := 8
def parityCountLimit : Nat := 16

def restingPositions : List Rat :=
  ((List.range stepLimit).flatMap fun i =>
    let q := i + 1
    (List.range (2 * q)).filterMap fun j =>
      let p : Nat := j + 1
      if p.gcd q = 1 then some ((p : Rat) / q) else none).mergeSort (· ≤ ·)

def landing (point : Rat) (pieces : Nat) : Nat × Bool :=
  let scaled := point * pieces
  (scaled.floor.toNat, scaled.den == 1)

def midpoint (a b : Rat) : Rat := (a + b) / 2

def midpointEndpoints : Array Rat :=
  let endpoints := restingPositions.filter (· ≤ 1) |>.filter (fun x => x.den ≤ midpointDenominatorLimit)
  (endpoints ++ [0]).mergeSort (· ≤ ·) |>.toArray

def parityReading (count : Nat) : Bool × Nat × Nat :=
  (count % 2 == 0, count ^ 2, 2 * count ^ 2)

abbrev Point := Int × Int
abbrev Triangle := Point × Point × Point

def initialTriangles : List Triangle :=
  [((0, 0), (1, 0), (0, 1)), ((1, 1), (0, 1), (1, 0)),
   ((2, 1), (2, 2), (1, 1)), ((1, 2), (1, 1), (2, 2))]

def finalTriangles : List Triangle :=
  [((0, 0), (1, 0), (0, 1)), ((2, 0), (2, 1), (1, 0)),
   ((2, 2), (1, 2), (2, 1)), ((0, 2), (0, 1), (1, 2))]

def diagonalSquare : List Point := [(1, 0), (2, 1), (1, 2), (0, 1)]

def nextApproximation (p q : Nat) : Nat × Nat := (p + 2 * q, p + q)

def approximation : Nat → Nat × Nat
  | 0 => (1, 1)
  | n + 1 => let (p, q) := approximation n; nextApproximation p q

def approximations : Array (Nat × Nat) :=
  (List.range approximationCount).toArray.map approximation

def areaDifference (p q : Nat) : Int := (p : Int)^2 - 2 * (q : Int)^2

end Tessella.Exact.NumberLine
