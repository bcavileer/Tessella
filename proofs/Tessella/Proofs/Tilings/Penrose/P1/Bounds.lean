module

public import Tessella.Exact.Tilings.Penrose.P1
public import Tessella.Exact.Tilings.Penrose.P1Generator
public import Tessella.Proofs.Core.Algebra.Zeta10
public import Tessella.Proofs.Tilings.Penrose.ExactBridge.ExactP2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Complex geometry of exact Penrose P1 outlines

Because every edge of the exact {lit}`ℤ[ζ₁₀]` pentagon, star, boat, and diamond
outlines is a power-of-{lit}`ζ` multiple of `diamondEdge = ζ² - 1`, proving that all
four prototiles have equal non-zero edge length in {lean}`ℂ` reduces to a few lines
of algebraic {lit}`ζ` identities (contrast with hundreds of lines of trig).
-/

public section

namespace Tessella.Exact.P1

open Tessella.Proofs.P2

private def edgeDirections : Kind → Array (Fin 10)
  | .pent => #[0, 2, 4, 6, 8]
  | .star => #[1, 9, 3, 1, 5, 3, 7, 5, 9, 7]
  | .boat => #[9, 7, 1, 9, 3, 4, 5]
  | .diamond => #[1, 2, 6, 7]

set_option linter.unusedSimpArgs false in
theorem base_edges (kind : Kind) : BaseEdges kind := by
  let dirs := edgeDirections kind
  cases kind <;> unfold BaseEdges <;> intro i
  all_goals
    have hi := i.isLt
    simp [baseOutline, pentOutline, starOutline, boatOutline] at hi
    interval_cases hv : i.val
    all_goals
      refine ⟨dirs[i.val]!, ?_⟩
      simp [hv, dirs, edgeDirections, baseOutline, pentOutline, starOutline, boatOutline,
        pentVertex, starTip, starNotch, diamondTip, diamondSide, twicePhi, goldenRatio,
        inverseGoldenRatio, diamondEdge, Zeta10.pow, Zeta10.scale, Zeta10.mul, Zeta10.one,
        Zeta10.zeta, Zeta10.rotate, Zeta10.rotateStep, HSub.hSub, Sub.sub, Zeta10.sub,
        Zeta10.instAdd, Zeta10.instMul, Zeta10.instNeg, Zeta10.add, Zeta10.neg]
      decide

/-- The executable deflation factor is multiplication by `φ⁻²` in {lean}`ℂ`. -/
theorem deflation_toComplex :
    Zeta10.toComplexHom deflation = ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) := by
  have hinv : inverseGoldenRatio = Tessella.Exact.P2.inverseGoldenRatio := rfl
  have h := Tessella.Proofs.ExactP2.toComplex_inverseGoldenRatio
  have hreal : 1 - Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ ^ 2 := by
    linarith [Tessella.Proofs.P2.inverse_golden_ratio_square]
  simp only [deflation, map_sub, Zeta10.toComplexHom_one, hinv, h]
  exact_mod_cast hreal

theorem deflation_scales (z : Zeta10) :
    Zeta10.toComplexHom (deflation * z) =
      ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) * Zeta10.toComplexHom z := by
  rw [map_mul, deflation_toComplex]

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

/-- The exact outline used by the renderer has the common P1 edge length,
regardless of its center, kind, or rotation. Coordinates are doubled. -/
theorem outline_edge_normSq (tile : PatchTile) (i : Fin (baseOutline tile.kind).size) :
    let vertices := outline tile Zeta10.one
    Complex.normSq (Zeta10.toComplexHom vertices[(i.val + 1) % vertices.size]! -
      Zeta10.toComplexHom vertices[i.val]!) = 4 * p1EdgeLengthSq := by
  let source := baseOutline tile.kind
  let n := (i.val + 1) % source.size
  let vertices := outline tile Zeta10.one
  have hn : n < source.size := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
  have hv : vertices.size = source.size := by simp [vertices, source, outline]
  have hn' : n < vertices.size := by simpa [hv] using hn
  have hi' : i.val < vertices.size := by simpa only [hv, source] using i.isLt
  obtain ⟨k, hk⟩ := base_edges tile.kind i
  change source[n]! - source[i.val]! = _ at hk
  rw [getElem!_pos source n hn, getElem!_pos source i.val i.isLt] at hk
  have he : Zeta10.toComplexHom source[n] - Zeta10.toComplexHom source[i.val] =
      ζ ^ k.val * (2 * Zeta10.toComplexHom diamondEdge) := by
    rw [← map_sub, hk, Zeta10.toComplexHom_rotate, Zeta10.toComplexHom_scale]
    norm_num
  dsimp only
  rw [show (outline tile Zeta10.one).size = source.size from hv]
  change Complex.normSq (Zeta10.toComplexHom vertices[n]! -
    Zeta10.toComplexHom vertices[i.val]!) = _
  rw [getElem!_pos vertices n hn', getElem!_pos vertices i.val hi']
  simp only [vertices, outline, Array.getElem_map, map_add, Zeta10.toComplexHom_rotate,
    map_mul, Zeta10.toComplexHom_one, one_mul]
  change Complex.normSq (Zeta10.toComplexHom tile.center +
    ζ ^ tile.rotation * Zeta10.toComplexHom source[n] -
    (Zeta10.toComplexHom tile.center + ζ ^ tile.rotation *
      Zeta10.toComplexHom source[i.val])) = _
  rw [show Zeta10.toComplexHom tile.center +
    ζ ^ tile.rotation * Zeta10.toComplexHom source[n] -
    (Zeta10.toComplexHom tile.center + ζ ^ tile.rotation *
      Zeta10.toComplexHom source[i.val]) =
    ζ ^ tile.rotation * (Zeta10.toComplexHom source[n] -
      Zeta10.toComplexHom source[i.val]) by ring, he]
  simp [Complex.normSq_mul, normSq_zeta_pow, p1EdgeLengthSq]
  norm_num

/-- Every edge of the exact pentagon has squared length {name}`p1EdgeLengthSq`. -/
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
length {name}`p1EdgeLengthSq`. -/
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

/-- The boat's base edge (connecting notch 1 to notch 3) has squared length {name}`p1EdgeLengthSq`. -/
theorem boat_base_edge_normSq :
    Complex.normSq (Zeta10.toComplexHom (starNotch 3) -
      Zeta10.toComplexHom (starNotch 1)) = p1EdgeLengthSq := by
  rw [← map_sub, boat_base_edge, map_mul, Zeta10.toComplexHom_powRaw,
    Zeta10.toComplexHom_zeta, Complex.normSq_mul, normSq_zeta_pow, one_mul, p1EdgeLengthSq]

/-- All four edges of the exact 36° diamond have squared length {name}`p1EdgeLengthSq`. -/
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

end Tessella.Exact.P1
