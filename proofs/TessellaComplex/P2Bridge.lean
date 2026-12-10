module

public import TessellaComplex.P2
public import TessellaProofs.Pruning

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
  ⟨tri.kind, ofPoint tri.a, ofPoint tri.b, ofPoint tri.c⟩

/-- Coordinate interpolation and complex interpolation agree. -/
theorem ofPoint_lerp (a b : TessellaProofs.Point) (t : ℝ) :
    ofPoint (TessellaProofs.lerp a b t) = lineMap (ofPoint a) (ofPoint b) t := by
  cases a
  cases b
  apply Complex.ext <;> simp [ofPoint, TessellaProofs.lerp, lineMap] <;> ring

/-- The isolated Complex P2 branch definitions agree with the legacy model. -/
theorem ofTriangle_children (tri : TessellaProofs.Triangle) (t : ℝ) :
    (TessellaProofs.p2Children tri t).map ofTriangle =
      children (ofTriangle tri) t := by
  cases tri with
  | mk kind a b c =>
    cases kind <;>
      simp [TessellaProofs.p2Children, children, ofTriangle, ofPoint_lerp]

end TessellaComplex.P2
