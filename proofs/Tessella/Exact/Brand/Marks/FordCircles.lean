module

/-!
# Number Theory mark: Ford circles

Above each fraction {lit}`p / q` in lowest terms on {lit}`[0, 1]` with {lit}`q ≤ 5` stands the
circle of radius {lit}`1 / (2q²)` tangent to the line at that point. Two such circles touch
exactly when {lit}`|ps − qr| = 1`, the condition for neighbours in a Farey sequence; any other
two are disjoint. The kernel checks this for every pair with exact rational arithmetic.
-/

@[expose] public section

namespace Tessella.Exact.Marks.FordCircles

/-- The Farey sequence of order five, as {lit}`(p, q)` pairs in increasing order. -/
def fractions : List (Nat × Nat) :=
  [(0, 1), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (3, 5), (2, 3), (3, 4), (4, 5), (1, 1)]

/-- Every {lit}`p / q` in lowest terms with {lit}`0 ≤ p ≤ q ≤ 5`. -/
def reduced : List (Nat × Nat) :=
  (List.range 5).flatMap fun i =>
    (List.range (i + 2)).filterMap fun p =>
      if Nat.gcd p (i + 1) == 1 then some (p, i + 1) else none

structure Circle where
  x : Rat
  y : Rat
  radius : Rat
  deriving DecidableEq, Repr

def circleOf (pq : Nat × Nat) : Circle :=
  let r : Rat := 1 / (2 * (pq.2 : Rat) ^ 2)
  ⟨(pq.1 : Rat) / pq.2, r, r⟩

def circles : List Circle := fractions.map circleOf

/-- {lit}`ps − qr` for two fractions. -/
def det (a b : Nat × Nat) : Int := (a.1 : Int) * b.2 - (a.2 : Int) * b.1

/-- Squared distance between centres minus the squared sum of the radii. -/
def gap (a b : Circle) : Rat :=
  (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2 - (a.radius + b.radius) ^ 2

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: rest => rest.map (a, ·) ++ pairs rest

def tangentOrApart (a b : Nat × Nat) : Bool :=
  let g := gap (circleOf a) (circleOf b)
  if (det a b).natAbs == 1 then g == 0 else decide (0 < g)

/-- The sequence contains each reduced fraction of denominator at most five exactly once. -/
theorem fractions_complete : fractions.Perm reduced := by
  decide +kernel

theorem fractions_increasing :
    (fractions.zip (fractions.drop 1)).all (fun (a, b) => decide (det a b < 0)) = true := by
  decide +kernel

/-- Circles touch exactly at Farey neighbours, and every other pair is disjoint. -/
theorem tangent_iff_neighbours : (pairs fractions).all (fun (a, b) => tangentOrApart a b) = true := by
  decide +kernel

/-- Adjacent fractions in the sequence are Farey neighbours, so their circles touch. -/
theorem adjacent_touch :
    (fractions.zip (fractions.drop 1)).all (fun (a, b) => (det a b).natAbs == 1) = true := by
  decide +kernel

end Tessella.Exact.Marks.FordCircles
