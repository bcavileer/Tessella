module

public import Tessella.Proofs.Tilings.Penrose.ExactBridge.ComplexP2
public import Tessella.Proofs.Tilings.Penrose.Substitution.Pruning
public import Tessella.Proofs.Tilings.Penrose.Substitution.Wheel

/-!
# Bridge between the {lit}`Triangle` carrier and {lit}`Exact.P2.Half ℂ`

With the plane model unified over {lean}`ℂ`, vertices coincide directly and this
module connects the {name}`Bool`-tagged {lit}`Triangle` carrier to {lit}`Exact.P2.Half ℂ`.
-/

@[expose] public section

namespace Tessella.Proofs.P2

/-- Vertex identity map (kept as a named bridge helper for readability). -/
abbrev ofPoint (p : ℂ) : ℂ := p

/-- Interpret a {name}`Bool`-tagged Robinson half-triangle in the typed {lit}`P2.Half ℂ` model. -/
def ofTriangle (tri : Tessella.Proofs.Triangle) : Triangle :=
  ⟨Tessella.Exact.P2.Kind.ofBool tri.kind, tri.a, tri.b, tri.c⟩

/-- A trigonometric wheel ray is the same Complex unit-vector ray. -/
theorem ofPoint_wheelRay (radius angle : ℝ) :
    ofPoint (Tessella.Proofs.wheelRay radius angle) = ray radius angle := by
  apply Complex.ext
  · simp [ofPoint, Tessella.Proofs.wheelRay, ray, unit, Complex.exp_ofReal_mul_I_re]
  · simp [ofPoint, Tessella.Proofs.wheelRay, ray, unit, Complex.exp_ofReal_mul_I_im]

theorem ofPoint_wheelOrigin : ofPoint Tessella.Proofs.wheelOrigin = 0 := rfl

theorem ofPoint_injective : Function.Injective ofPoint := Function.injective_id

theorem unit_neg_pi_div_five : unit (-(Real.pi / 5)) = ζ⁻¹ := by
  rw [unit]
  rw [show ((-(Real.pi / 5) : ℝ) : ℂ) * Complex.I =
      -((Real.pi / 5 : ℂ) * Complex.I) by push_cast; ring_nf,
    Complex.exp_neg]
  rw [show Complex.exp ((Real.pi / 5 : ℂ) * Complex.I) = ζ by
    simpa [unit] using unit_pi_div_five]

theorem ofPoint_lineMap (a b : ℂ) (t : ℝ) :
    ofPoint (Tessella.Proofs.lineMap a b t) = lineMap (ofPoint a) (ofPoint b) t := rfl

/-- The isolated Complex P2 branch definitions agree with {name}`p2Children`. -/
theorem ofTriangle_children (tri : Tessella.Proofs.Triangle) (t : ℝ) :
    (Tessella.Proofs.p2Children tri t).map ofTriangle =
      children (ofTriangle tri) t := by
  cases tri with
  | mk kind a b c =>
    cases kind <;>
      simp [Tessella.Proofs.p2Children, children, Tessella.Exact.P2.Half.children,
        ofTriangle, Tessella.Exact.P2.Kind.ofBool, lineMap]

/-- A P2 seed triangle is the Complex model's same seed. -/
theorem ofTriangle_p2Wheel (radius rotation : ℝ) (i : Fin 5)
    (positive : Bool) :
    ofTriangle
        (Tessella.Proofs.p2WheelTriangle radius rotation i positive) =
      wheelTriangle radius rotation i positive := by
  cases positive <;>
    simp [ofTriangle, Tessella.Proofs.p2WheelTriangle, wheelTriangle,
      Tessella.Exact.P2.Kind.ofBool,
      show Tessella.Proofs.wheelOrigin = 0 from rfl,
      show ∀ r a, Tessella.Proofs.wheelRay r a = ray r a from ofPoint_wheelRay,
      ray_add_angle, unit_pi_div_five, unit_neg_pi_div_five]

end Tessella.Proofs.P2
