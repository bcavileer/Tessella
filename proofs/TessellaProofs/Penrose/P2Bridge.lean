module

public import TessellaProofs.Penrose.P2
public import TessellaProofs.Penrose.Pruning
public import TessellaProofs.Penrose.Wheel

/-!
# Bridge from the coordinate P2 model

This file is a temporary validation bridge for the foundation experiment.
It is deliberately not part of the executable generator.
-/

@[expose] public section

namespace TessellaComplex.P2

/-- Interpret the legacy coordinate point as a complex number. -/
def ofPoint (p : TessellaProofs.Point) : ℂ :=
  (p.x : ℂ) + (p.y : ℂ) * Complex.I

/-- Interpret a legacy Robinson half-triangle in the Complex model. -/
def ofTriangle (tri : TessellaProofs.Triangle) : Triangle :=
  ⟨TessellaExact.P2.Kind.ofBool tri.kind, ofPoint tri.a, ofPoint tri.b, ofPoint tri.c⟩

/-- A legacy trigonometric wheel ray is the same Complex unit-vector ray. -/
theorem ofPoint_wheelRay (radius angle : ℝ) :
    ofPoint (TessellaProofs.wheelRay radius angle) = ray radius angle := by
  apply Complex.ext
  · by_cases hr : radius = 0
    · simp [hr, ofPoint, TessellaProofs.wheelRay, ray, unit]
    · simp [ofPoint, TessellaProofs.wheelRay, ray, unit,
        Complex.exp_ofReal_mul_I_re, hr]
      exact Complex.cos_ofReal_re angle
  · by_cases hr : radius = 0
    · simp [hr, ofPoint, TessellaProofs.wheelRay, ray, unit]
    · simp [ofPoint, TessellaProofs.wheelRay, ray, unit,
        Complex.exp_ofReal_mul_I_im, hr]
      exact Complex.sin_ofReal_re angle

theorem ofPoint_wheelOrigin : ofPoint TessellaProofs.wheelOrigin = 0 := by
  simp [ofPoint, TessellaProofs.wheelOrigin]

theorem ofPoint_injective : Function.Injective ofPoint := by
  intro left right h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  cases left
  cases right
  simp [ofPoint] at hx hy
  simp [hx, hy]

theorem unit_neg_pi_div_five : unit (-(Real.pi / 5)) = ζ⁻¹ := by
  rw [unit]
  rw [show ((-(Real.pi / 5) : ℝ) : ℂ) * Complex.I =
      -((Real.pi / 5 : ℂ) * Complex.I) by push_cast; ring_nf,
    Complex.exp_neg]
  rw [show Complex.exp ((Real.pi / 5 : ℂ) * Complex.I) = ζ by
    simpa [unit] using unit_pi_div_five]

/-- Coordinate interpolation and complex interpolation agree. -/
theorem ofPoint_lerp (a b : TessellaProofs.Point) (t : ℝ) :
    ofPoint (TessellaProofs.lerp a b t) = lineMap (ofPoint a) (ofPoint b) t := by
  cases a
  cases b
  apply Complex.ext <;> simp [ofPoint, TessellaProofs.lerp, lineMap, TessellaComplex.lineMap]

/-- The isolated Complex P2 branch definitions agree with the legacy model. -/
theorem ofTriangle_children (tri : TessellaProofs.Triangle) (t : ℝ) :
    (TessellaProofs.p2Children tri t).map ofTriangle =
      children (ofTriangle tri) t := by
  cases tri with
  | mk kind a b c =>
    cases kind <;>
      simp [TessellaProofs.p2Children, children, TessellaExact.P2.Half.children,
        ofTriangle, TessellaExact.P2.Kind.ofBool, ofPoint_lerp]

/-- A legacy P2 seed triangle is the Complex model's same seed. -/
theorem ofTriangle_p2Wheel (radius rotation : ℝ) (i : Fin 5)
    (positive : Bool) :
    ofTriangle
        (TessellaProofs.p2WheelTriangle radius rotation i positive) =
      wheelTriangle radius rotation i positive := by
  cases positive <;>
    simp [ofTriangle, TessellaProofs.p2WheelTriangle, wheelTriangle,
      TessellaExact.P2.Kind.ofBool, ofPoint_wheelOrigin, ofPoint_wheelRay,
      ray_add_angle, unit_pi_div_five, unit_neg_pi_div_five]

end TessellaComplex.P2
