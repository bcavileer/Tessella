module

public import TessellaProofs.Plane
import Mathlib.Tactic.Ring

public section

namespace TessellaProofs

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

end TessellaProofs
