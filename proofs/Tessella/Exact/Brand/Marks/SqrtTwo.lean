module

public import Tessella.Exact.Brand.Marks.Plane

/-!
# Numbers on the Line mark: the compass construction of √2

A unit square stands on the number line. Its diagonal has squared length two, and a compass
centred at zero swings the far corner down onto the line at {lit}`√2`, between the marks at one
and two. Points are exact in {lit}`ℤ[√2]`. No fraction squares to two, so the arc lands on a
point no ruler of rational marks can name.
-/

@[expose] public section

namespace Tessella.Exact.Marks.SqrtTwo

open Tessella.Exact

/-- {lit}`a + b√2`. -/
def q2 (a b : Int) : QuadraticInt 2 := ⟨a, b⟩

def p2 (ax bx ay by_ : Int) : PointQ 2 := ⟨q2 ax bx, q2 ay by_⟩

def origin : PointQ 2 := p2 0 0 0 0

/-- The unit square on {lit}`[0, 1]`, counter-clockwise from the origin. -/
def square : Polygon 2 := [origin, p2 1 0 0 0, p2 1 0 1 0, p2 0 0 1 0]

/-- The far corner of the square, where the compass starts. -/
def corner : PointQ 2 := p2 1 0 1 0

/-- Where the arc meets the line. -/
def landing : PointQ 2 := p2 0 1 0 0

/-- Integer marks drawn on the line. -/
def ticks : List Int := [0, 1, 2]

theorem square_convex : convexCCW square = true := by decide +kernel

/-- The arc is centred at the origin: both ends are at squared distance two. -/
theorem arc_radius :
    corner.squaredLength.a = 2 ∧ corner.squaredLength.b = 0 ∧
      landing.squaredLength.a = 2 ∧ landing.squaredLength.b = 0 := by
  decide +kernel

/-- The landing point lies on the line, and its coordinate squares to two. -/
theorem landing_squares_to_two :
    (landing.x * landing.x).a = 2 ∧ (landing.x * landing.x).b = 0 ∧
      landing.y.a = 0 ∧ landing.y.b = 0 := by
  decide +kernel

theorem landing_between_one_and_two :
    (landing.x - q2 1 0).isPos = true ∧ (q2 2 0 - landing.x).isPos = true := by
  decide +kernel

theorem even_of_mul_self_even {p : Nat} (h : p * p % 2 = 0) : p % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
  · exact h0
  · rw [Nat.mul_mod, h1] at h; simp at h

theorem nat_mul_self_ne_two_mul : ∀ q p : Nat, 0 < q → p * p ≠ 2 * (q * q) := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro p hq h
    have hp : p % 2 = 0 := even_of_mul_self_even (by rw [h]; exact Nat.mul_mod_right 2 _)
    obtain ⟨a, rfl⟩ : ∃ a, p = 2 * a := ⟨p / 2, by omega⟩
    have h2 : q * q = 2 * (a * a) := by grind
    have hq2 : q % 2 = 0 := even_of_mul_self_even (by rw [h2]; exact Nat.mul_mod_right 2 _)
    obtain ⟨b, rfl⟩ : ∃ b, q = 2 * b := ⟨q / 2, by omega⟩
    exact ih b (by omega) a (by omega) (by grind)

/-- No fraction {lit}`p / q` squares to two. -/
theorem no_rational_square_root (p q : Int) (hq : q ≠ 0) : p * p ≠ 2 * (q * q) := by
  intro h
  have := congrArg Int.natAbs h
  simp only [Int.natAbs_mul] at this
  exact nat_mul_self_ne_two_mul q.natAbs p.natAbs (by omega) (by simpa using this)

end Tessella.Exact.Marks.SqrtTwo
