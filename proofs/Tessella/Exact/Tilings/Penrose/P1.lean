module

public import Tessella.Exact.Algebra.Zeta10

/-!
# Exact Penrose P1 outlines over {lit}`ℤ[ζ₁₀]`

Represents the four Penrose P1 prototile outlines (pentagon, star, boat, and
36° diamond) directly in {lit}`ℤ[ζ₁₀]`, scaled so the pentagon circumradius is 1
and every prototile edge has exact length `|ζ₁₀² - 1|`.
-/

public section

namespace Tessella.Exact.P1

/-- Exact golden ratio `φ = ζ₁₀ + ζ₁₀⁹` in {lit}`ℤ[ζ₁₀]`. -/
@[expose] def goldenRatio : Zeta10 :=
  Zeta10.zeta + Zeta10.pow Zeta10.zeta 9

/-- Exact inverse golden ratio {lit}`φ⁻¹ = φ - 1` in {lit}`ℤ[ζ₁₀]`. -/
@[expose] def inverseGoldenRatio : Zeta10 :=
  goldenRatio - Zeta10.one

theorem goldenRatio_mul_inv : goldenRatio * inverseGoldenRatio = Zeta10.one := rfl

/-- Regular pentagon vertices {lit}`ζ₁₀ ^ (2 * k)` (`k = 0..4`). -/
@[expose] def pentVertex (k : Nat) : Zeta10 :=
  Zeta10.pow Zeta10.zeta (2 * k)

@[expose] def pentOutline : Array Zeta10 :=
  #[pentVertex 0, pentVertex 1, pentVertex 2, pentVertex 3, pentVertex 4]

/-- Star tip {lit}`φ * ζ₁₀ ^ (2 * k)` and notch {lit}`φ⁻¹ * ζ₁₀ ^ (2 * k + 1)`. -/
@[expose] def starTip (k : Nat) : Zeta10 :=
  goldenRatio * Zeta10.pow Zeta10.zeta (2 * k)

@[expose] def starNotch (k : Nat) : Zeta10 :=
  inverseGoldenRatio * Zeta10.pow Zeta10.zeta (2 * k + 1)

@[expose] def starOutline : Array Zeta10 :=
  #[starTip 0, starNotch 0, starTip 1, starNotch 1, starTip 2,
    starNotch 2, starTip 3, starNotch 3, starTip 4, starNotch 4]

/-- Boat outline sharing 7 vertices of the exact star. -/
@[expose] def boatOutline : Array Zeta10 :=
  #[starTip 4, starNotch 4, starTip 0, starNotch 0,
    starTip 1, starNotch 1, starNotch 3]

/-- Exact 36° diamond (thin rhombus) with edge vectors `ζ₁₀² - 1` and `ζ₁₀ * (ζ₁₀² - 1)`. -/
@[expose] def diamondEdge : Zeta10 :=
  Zeta10.pow Zeta10.zeta 2 - Zeta10.one

@[expose] def diamondOutline : Array Zeta10 :=
  let u := diamondEdge
  let v := Zeta10.zeta * diamondEdge
  #[Zeta10.zero, u, u + v, v]

/-- Algebraic edge-vector identities: every P1 prototile edge is a root-of-unity
multiple of `diamondEdge = ζ₁₀² - 1`, so all edges share the exact same length. -/
theorem star_tip_notch_edge : starTip 0 - starNotch 0 = Zeta10.pow Zeta10.zeta 6 * diamondEdge := by
  rfl

theorem star_notch_next_tip_edge :
    starTip 1 - starNotch 0 = Zeta10.pow Zeta10.zeta 9 * diamondEdge := by
  rfl

theorem boat_base_edge :
    starNotch 3 - starNotch 1 = Zeta10.pow Zeta10.zeta 4 * diamondEdge := by
  rfl

end Tessella.Exact.P1
