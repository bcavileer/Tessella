module

public import Tessella.Proofs.Tilings.Penrose.Substitution.Coverage
import Mathlib.Tactic.Ring


/-!
# Tessella.Proofs.Tilings.Penrose.Substitution.P2Area

* **Assurance tier:** Exact model (Mathlib proof).
* **Proof boundary:** Proves properties of the exact mathematical model under standard axioms; does not verify host {name}`Float` pruning or rendering.
-/

public section

namespace Tessella.Proofs

theorem twiceSignedArea_eq_triangleDeterminant (a b c : ℂ) :
    signedArea a b c = triangleDeterminant a b c := by
  simp [signedArea, triangleDeterminant]
  ring

/-- The second kite child has the opposite vertex orientation. -/
theorem kiteSubdivision_preserves_area (a b c : ℂ) (t : ℝ) :
    signedArea (lineMap b c t) (lineMap a b t) b -
        signedArea (lineMap a b t) a (lineMap b c t) +
        signedArea c a (lineMap b c t) =
      signedArea a b c := by
  simp [signedArea, lineMap]
  ring

/-- The second dart child has the opposite vertex orientation. -/
theorem dartSubdivision_preserves_area (a b c : ℂ) (t : ℝ) :
    signedArea b (lineMap c a t) a -
        signedArea (lineMap c a t) c b =
      signedArea a b c := by
  simp [signedArea, lineMap]
  ring

/-- Signed-area preservation stated directly over {name}`p2Children`. -/
theorem p2Children_preserves_area (tri : Triangle) (t : ℝ) :
    (match p2Children tri t with
    | [c1, c2, c3] =>
        signedArea c1.a c1.b c1.c - signedArea c2.a c2.b c2.c +
          signedArea c3.a c3.b c3.c
    | [c1, c2] =>
        signedArea c1.a c1.b c1.c - signedArea c2.a c2.b c2.c
    | _ => 0) = signedArea tri.a tri.b tri.c := by
  cases tri with
  | mk kind a b c =>
    cases kind
    · simpa [p2Children] using kiteSubdivision_preserves_area a b c t
    · simpa [p2Children] using dartSubdivision_preserves_area a b c t

end Tessella.Proofs
