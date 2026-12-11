module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace TessellaProofs

@[ext] structure Point where
  x : ℝ
  y : ℝ

def squaredDistance (a b : Point) : ℝ := (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2

theorem squaredDistance_comm (a b : Point) : squaredDistance a b = squaredDistance b a := by
  simp [squaredDistance]
  ring

theorem squaredDistance_self (a : Point) : squaredDistance a a = 0 := by
  simp [squaredDistance]

theorem ne_of_squaredDistance_ne_zero {a b : Point} (h : squaredDistance a b ≠ 0) : a ≠ b := by
  intro he
  subst he
  exact h (squaredDistance_self a)

def subtract (p q : Point) : Point :=
  ⟨p.x - q.x, p.y - q.y⟩

def lerp (p q : Point) (t : ℝ) : Point :=
  ⟨(1 - t) * p.x + t * q.x, (1 - t) * p.y + t * q.y⟩

def cross (u v : Point) : ℝ :=
  u.x * v.y - u.y * v.x

def twiceSignedArea (a b c : Point) : ℝ :=
  cross (subtract b a) (subtract c a)

end TessellaProofs
