module

public import Tessella.Proofs.Tilings.Penrose.Substitution.Pruning
import Mathlib.Tactic.Ring


/-!
# Tessella.Proofs.Tilings.Penrose.Substitution.P3Area

* **Assurance tier:** Exact model (Mathlib proof).
* **Proof boundary:** Proves properties of the exact mathematical model under standard axioms; does not verify host {name}`Float` pruning or rendering.
-/

public section

namespace Tessella.Proofs

/--
The acute P3 branch replaces {lit}`(a, b, c)` with {lit}`(c, p, b)` and {lit}`(p, c, a)`,
where {lit}`p` lies at parameter {name}`t` along {name}`a`–{name}`b`, as in {lit}`subdivideP3`.
-/
theorem acuteSubdivision_preserves_area (a b c : ℂ) (t : ℝ) :
    signedArea c (lineMap a b t) b +
        signedArea (lineMap a b t) c a =
      signedArea a b c := by
  simp [signedArea, lineMap]
  ring

/-- The two last gnomon children have the opposite vertex orientation. -/
theorem gnomonSubdivision_preserves_area (a b c : ℂ) (t : ℝ) :
    signedArea (lineMap b c t) c a -
        signedArea (lineMap b a t) (lineMap b c t) b -
        signedArea (lineMap b c t) (lineMap b a t) a =
      signedArea a b c := by
  simp [signedArea, lineMap]
  ring

/-- Signed-area preservation stated directly over {name}`p3Children`. -/
theorem p3Children_preserves_area (tri : Triangle) (t : ℝ) :
    (match p3Children tri t with
    | [c1, c2] =>
        signedArea c1.a c1.b c1.c + signedArea c2.a c2.b c2.c
    | [c1, c2, c3] =>
        signedArea c1.a c1.b c1.c - signedArea c2.a c2.b c2.c -
          signedArea c3.a c3.b c3.c
    | _ => 0) = signedArea tri.a tri.b tri.c := by
  cases tri with
  | mk kind a b c =>
    cases kind
    · simpa [p3Children] using acuteSubdivision_preserves_area a b c t
    · simpa [p3Children] using gnomonSubdivision_preserves_area a b c t

end Tessella.Proofs
