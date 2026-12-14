module

public import TessellaProofs.Penrose.Pruning
import Mathlib.Tactic.Ring

public section

namespace TessellaProofs

/--
The acute P3 branch replaces `(a, b, c)` with `(c, p, b)` and `(p, c, a)`,
where `p` lies at parameter `t` along `a`–`b`, as in `subdivideP3`.
-/
theorem acuteSubdivision_preserves_area (a b c : Point) (t : ℝ) :
    twiceSignedArea c (lerp a b t) b +
        twiceSignedArea (lerp a b t) c a =
      twiceSignedArea a b c := by
  simp [twiceSignedArea, cross, subtract, lerp]
  ring

/-- The two last gnomon children have the opposite vertex orientation. -/
theorem gnomonSubdivision_preserves_area (a b c : Point) (t : ℝ) :
    twiceSignedArea (lerp b c t) c a -
        twiceSignedArea (lerp b a t) (lerp b c t) b -
        twiceSignedArea (lerp b c t) (lerp b a t) a =
      twiceSignedArea a b c := by
  simp [twiceSignedArea, cross, subtract, lerp]
  ring

/-- Signed-area preservation stated directly over `p3Children`. -/
theorem p3Children_preserves_area (tri : Triangle) (t : ℝ) :
    (match p3Children tri t with
    | [c1, c2] =>
        twiceSignedArea c1.a c1.b c1.c + twiceSignedArea c2.a c2.b c2.c
    | [c1, c2, c3] =>
        twiceSignedArea c1.a c1.b c1.c - twiceSignedArea c2.a c2.b c2.c -
          twiceSignedArea c3.a c3.b c3.c
    | _ => 0) = twiceSignedArea tri.a tri.b tri.c := by
  cases tri with
  | mk kind a b c =>
    cases kind
    · simpa [p3Children] using acuteSubdivision_preserves_area a b c t
    · simpa [p3Children] using gnomonSubdivision_preserves_area a b c t

end TessellaProofs
