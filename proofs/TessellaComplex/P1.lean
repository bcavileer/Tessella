module

public import TessellaExact.P1
public import TessellaComplex.Zeta10
import Mathlib.Tactic.Ring

/-!
# Complex geometry of exact Penrose P1 outlines

Because every edge of the exact `ℤ[ζ₁₀]` pentagon, star, boat, and diamond
outlines is a power-of-`ζ` multiple of `diamondEdge = ζ² - 1`, proving that all
four prototiles have equal non-zero edge length in `ℂ` reduces to a few lines
of algebraic `ζ` identities (contrast with hundreds of lines of trig).
-/

public section

namespace TessellaExact.P1

open TessellaComplex.P2

/-- Squared Euclidean edge length of the unit-circumradius P1 prototiles. -/
@[expose] noncomputable def p1EdgeLengthSq : ℝ :=
  Complex.normSq (Zeta10.toComplexHom diamondEdge)

theorem p1EdgeLengthSq_pos : 0 < p1EdgeLengthSq := by
  rw [p1EdgeLengthSq, Complex.normSq_pos]
  intro h
  have hz : diamondEdge = Zeta10.zero := Zeta10.toComplexHom_injective (by simpa using h)
  have h0 := congrArg Zeta10.c0 hz
  change (-1 : Int) = 0 at h0
  omega

private theorem normSq_zeta_pow (n : Nat) : Complex.normSq (ζ ^ n) = 1 := by
  have h1 : Complex.normSq ζ = 1 := by
    rw [← unit_pi_div_five, unit, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I]
    norm_num
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Complex.normSq_mul, ih, h1, one_mul]

/-- Every edge of the exact pentagon has squared length `p1EdgeLengthSq`. -/
theorem pent_edge_normSq (k : Nat) :
    Complex.normSq (Zeta10.toComplexHom (pentVertex (k + 1)) -
      Zeta10.toComplexHom (pentVertex k)) = p1EdgeLengthSq := by
  have h : Zeta10.toComplexHom (pentVertex (k + 1)) - Zeta10.toComplexHom (pentVertex k) =
      ζ ^ (2 * k) * Zeta10.toComplexHom diamondEdge := by
    simp only [pentVertex, diamondEdge, map_sub, Zeta10.toComplexHom_powRaw,
      Zeta10.toComplexHom_zeta, Zeta10.toComplexHom_one]
    have he : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [he, pow_add]
    ring
  rw [h, Complex.normSq_mul, normSq_zeta_pow, one_mul, p1EdgeLengthSq]

/-- Every tip-to-notch and notch-to-tip edge of the exact star has squared
length `p1EdgeLengthSq`. -/
theorem star_edges_normSq (k : Nat) :
    Complex.normSq (Zeta10.toComplexHom (starTip k) -
      Zeta10.toComplexHom (starNotch k)) = p1EdgeLengthSq ∧
    Complex.normSq (Zeta10.toComplexHom (starTip (k + 1)) -
      Zeta10.toComplexHom (starNotch k)) = p1EdgeLengthSq := by
  constructor
  · have h : Zeta10.toComplexHom (starTip k) - Zeta10.toComplexHom (starNotch k) =
        ζ ^ (2 * k) * Zeta10.toComplexHom (starTip 0 - starNotch 0) := by
      simp only [starTip, starNotch, map_sub, map_mul, Zeta10.toComplexHom_powRaw,
        Zeta10.toComplexHom_zeta, pow_add]
      ring
    rw [h, star_tip_notch_edge, Complex.normSq_mul, normSq_zeta_pow, one_mul,
      map_mul, Zeta10.toComplexHom_powRaw, Zeta10.toComplexHom_zeta,
      Complex.normSq_mul, normSq_zeta_pow, one_mul, p1EdgeLengthSq]
  · have h : Zeta10.toComplexHom (starTip (k + 1)) - Zeta10.toComplexHom (starNotch k) =
        ζ ^ (2 * k) * Zeta10.toComplexHom (starTip 1 - starNotch 0) := by
      simp only [starTip, starNotch, map_sub, map_mul, Zeta10.toComplexHom_powRaw,
        Zeta10.toComplexHom_zeta, pow_add]
      have he : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [he, pow_add]
      ring
    rw [h, star_notch_next_tip_edge, Complex.normSq_mul, normSq_zeta_pow, one_mul,
      map_mul, Zeta10.toComplexHom_powRaw, Zeta10.toComplexHom_zeta,
      Complex.normSq_mul, normSq_zeta_pow, one_mul, p1EdgeLengthSq]

/-- The boat's base edge (connecting notch 1 to notch 3) has squared length `p1EdgeLengthSq`. -/
theorem boat_base_edge_normSq :
    Complex.normSq (Zeta10.toComplexHom (starNotch 3) -
      Zeta10.toComplexHom (starNotch 1)) = p1EdgeLengthSq := by
  rw [← map_sub, boat_base_edge, map_mul, Zeta10.toComplexHom_powRaw,
    Zeta10.toComplexHom_zeta, Complex.normSq_mul, normSq_zeta_pow, one_mul, p1EdgeLengthSq]

/-- All four edges of the exact 36° diamond have squared length `p1EdgeLengthSq`. -/
theorem diamond_edges_normSq :
    let u := Zeta10.toComplexHom diamondEdge
    let v := Zeta10.toComplexHom (Zeta10.zeta * diamondEdge)
    Complex.normSq (u - 0) = p1EdgeLengthSq ∧
    Complex.normSq ((u + v) - u) = p1EdgeLengthSq ∧
    Complex.normSq (v - (u + v)) = p1EdgeLengthSq ∧
    Complex.normSq (0 - v) = p1EdgeLengthSq := by
  dsimp only
  have hv : Complex.normSq (Zeta10.toComplexHom (Zeta10.zeta * diamondEdge)) = p1EdgeLengthSq := by
    rw [map_mul, Zeta10.toComplexHom_zeta, Complex.normSq_mul,
      show Complex.normSq ζ = 1 by simpa using normSq_zeta_pow 1, one_mul, p1EdgeLengthSq]
  refine ⟨by simp [p1EdgeLengthSq], by simpa using hv, ?_, ?_⟩
  · rw [show Zeta10.toComplexHom (Zeta10.zeta * diamondEdge) -
      (Zeta10.toComplexHom diamondEdge + Zeta10.toComplexHom (Zeta10.zeta * diamondEdge)) =
      -Zeta10.toComplexHom diamondEdge by ring, Complex.normSq_neg]
    rfl
  · rw [zero_sub, Complex.normSq_neg]
    exact hv

end TessellaExact.P1
