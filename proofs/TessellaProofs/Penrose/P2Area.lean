module

public import TessellaProofs.Penrose.Coverage
import Mathlib.Tactic.Ring

public section

namespace TessellaProofs

theorem twiceSignedArea_eq_triangleDeterminant (a b c : Point) :
    twiceSignedArea a b c = triangleDeterminant a b c := by
  simp [twiceSignedArea, cross, subtract, triangleDeterminant]
  ring

/-- The second kite child has the opposite vertex orientation. -/
theorem kiteSubdivision_preserves_area (a b c : Point) (t : ℝ) :
    twiceSignedArea (lerp b c t) (lerp a b t) b -
        twiceSignedArea (lerp a b t) a (lerp b c t) +
        twiceSignedArea c a (lerp b c t) =
      twiceSignedArea a b c := by
  simp [twiceSignedArea, cross, subtract, lerp]
  ring

/-- The second dart child has the opposite vertex orientation. -/
theorem dartSubdivision_preserves_area (a b c : Point) (t : ℝ) :
    twiceSignedArea b (lerp c a t) a -
        twiceSignedArea (lerp c a t) c b =
      twiceSignedArea a b c := by
  simp [twiceSignedArea, cross, subtract, lerp]
  ring

/-- Signed-area preservation stated directly over `p2Children`. -/
theorem p2Children_preserves_area (tri : Triangle) (t : ℝ) :
    (match p2Children tri t with
    | [c1, c2, c3] =>
        twiceSignedArea c1.a c1.b c1.c - twiceSignedArea c2.a c2.b c2.c +
          twiceSignedArea c3.a c3.b c3.c
    | [c1, c2] =>
        twiceSignedArea c1.a c1.b c1.c - twiceSignedArea c2.a c2.b c2.c
    | _ => 0) = twiceSignedArea tri.a tri.b tri.c := by
  cases tri with
  | mk kind a b c =>
    cases kind
    · simpa [p2Children] using kiteSubdivision_preserves_area a b c t
    · simpa [p2Children] using dartSubdivision_preserves_area a b c t

end TessellaProofs
