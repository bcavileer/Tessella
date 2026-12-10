module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace TessellaProofs

structure Point where
  x : ℝ
  y : ℝ

def squaredDistance (a b : Point) : ℝ := (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2

def subtract (p q : Point) : Point :=
  ⟨p.x - q.x, p.y - q.y⟩

def lerp (p q : Point) (t : ℝ) : Point :=
  ⟨(1 - t) * p.x + t * q.x, (1 - t) * p.y + t * q.y⟩

def cross (u v : Point) : ℝ :=
  u.x * v.y - u.y * v.x

def twiceSignedArea (a b c : Point) : ℝ :=
  cross (subtract b a) (subtract c a)

end TessellaProofs
