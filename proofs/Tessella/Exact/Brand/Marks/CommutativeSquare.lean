module

/-!
# Proof & Verification mark: a commutative square

Two routes lead from the top-left corner of the square to the bottom-right: across then down,
or down then across. The square commutes when both routes give the same map. Here the maps
are concrete functions on the integers: add one and then double, or double and then add two.
The corners and arrows of the drawing are read from the same data.
-/

@[expose] public section

namespace Tessella.Exact.Marks.CommutativeSquare

/-- Across the top. -/
def g (x : Int) : Int := x + 1

/-- Down the right side. -/
def f (x : Int) : Int := 2 * x

/-- Down the left side. -/
def k (x : Int) : Int := 2 * x

/-- Across the bottom. -/
def h (x : Int) : Int := x + 2

theorem square_commutes : f ∘ g = h ∘ k := by
  funext x
  simp only [Function.comp, f, g, h, k]
  omega

/-- Corner positions in the drawing, on a 100-unit square: top-left, top-right, bottom-left,
bottom-right. -/
def corners : List (Int × Int) := [(26, 26), (74, 26), (26, 74), (74, 74)]

/-- Arrows as {lit}`(source, target)` corner indices: {lit}`g`, {lit}`f`, {lit}`k`, {lit}`h`. -/
def arrows : List (Nat × Nat) := [(0, 1), (1, 3), (0, 2), (2, 3)]

/-- The two routes, each a list of arrow indices. -/
def routes : List (List Nat) := [[0, 1], [2, 3]]

def chains (route : List Nat) : Bool :=
  let steps := route.filterMap (arrows[·]?)
  steps.length == route.length &&
    (steps.zip (steps.drop 1)).all (fun (a, b) => a.2 == b.1) &&
    steps.head?.map (·.1) == some 0 && steps.getLast?.map (·.2) == some 3

/-- Both routes are chains of arrows from the top-left corner to the bottom-right. -/
theorem routes_connect : routes.all chains = true := by decide

end Tessella.Exact.Marks.CommutativeSquare
