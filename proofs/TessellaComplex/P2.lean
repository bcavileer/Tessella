module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Narrow Complex P2 model

This module is an isolated foundation experiment. It models the P2
Robinson-triangle generator directly over `ℂ`; the executable exact
coefficient ring and its host export are intentionally separate.
-/

@[expose] public section

namespace TessellaComplex.P2

open Complex

/-- A linearly interpolated point of a segment in the complex plane. -/
def lineMap (a b : ℂ) (t : ℝ) : ℂ :=
  (1 - (t : ℂ)) * a + t * b

/-- The common P2 half-triangle representation. -/
structure Triangle where
  /-- `false` is a kite half and `true` is a dart half. -/
  kind : Bool
  a : ℂ
  b : ℂ
  c : ℂ

/-- The exact P2 Robinson subdivision used by the renderer. -/
def children (tri : Triangle) (t : ℝ) : List Triangle :=
  if tri.kind = false then
    let q := lineMap tri.a tri.b t
    let r := lineMap tri.b tri.c t
    [⟨true, r, q, tri.b⟩, ⟨false, q, tri.a, r⟩, ⟨false, tri.c, tri.a, r⟩]
  else
    let p := lineMap tri.c tri.a t
    [⟨true, tri.b, p, tri.a⟩, ⟨false, p, tri.c, tri.b⟩]

/-- Two halves have a directed P2 seam. -/
def SameOrderedSeam (left right : Triangle) : Prop :=
  left.kind = right.kind ∧ left.b = right.b ∧ left.c = right.c

/-- Two halves have the same geometric seam, with either endpoint order. -/
def SameSeam (left right : Triangle) : Prop :=
  left.kind = right.kind ∧
    ((left.b = right.b ∧ left.c = right.c) ∨
      (left.b = right.c ∧ left.c = right.b))

/-- The primitive tenth root used to enumerate the fivefold wheel. -/
noncomputable def ζ : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 10)

/-- A unit complex number representing a real angle. -/
noncomputable def unit (angle : ℝ) : ℂ :=
  Complex.exp ((angle : ℂ) * Complex.I)

/-- A wheel ray represented as radius times a unit direction. -/
noncomputable def ray (radius angle : ℝ) : ℂ :=
  (radius : ℂ) * unit angle

/-- A P2 wheel seed indexed intrinsically by `Fin 5`. -/
noncomputable def wheelTriangle (radius rotation : ℝ) (i : Fin 5)
    (positive : Bool) : Triangle :=
  let axis := ray radius ((2 * Real.pi * (i : ℝ)) / 5 + rotation)
  let side := if positive then ζ else ζ⁻¹
  ⟨false, axis, 0, axis * side⟩

/-- The positive and negative seeds around one axis share the radius axis. -/
theorem wheel_same_axis (radius rotation : ℝ) (i : Fin 5) :
    (wheelTriangle radius rotation i true).a =
      (wheelTriangle radius rotation i false).a ∧
      (wheelTriangle radius rotation i true).b =
        (wheelTriangle radius rotation i false).b := by
  simp [wheelTriangle]

/-- `ζ` is a primitive tenth root, which justifies cyclotomic arithmetic. -/
theorem zeta_isPrimitiveRoot : IsPrimitiveRoot ζ 10 := by
  simpa [ζ] using Complex.isPrimitiveRoot_exp 10 (by norm_num)

/-- The complete unit wheel closes after five two-step rotations. -/
theorem zeta_wheel_closes : ζ ^ 10 = 1 :=
  zeta_isPrimitiveRoot.pow_eq_one

/-- Interpolation is preserved by a common complex multiplication. -/
theorem lineMap_mul (s a b : ℂ) (t : ℝ) :
    s * lineMap a b t = lineMap (s * a) (s * b) t := by
  simp [lineMap]
  ring

/-- P2 subdivision is invariant under a common complex multiplication. -/
theorem children_mul (s : ℂ) (tri : Triangle) (t : ℝ) :
    (children tri t).map (fun child =>
      ⟨child.kind, s * child.a, s * child.b, s * child.c⟩) =
      children ⟨tri.kind, s * tri.a, s * tri.b, s * tri.c⟩ t := by
  cases tri with
  | mk kind a b c =>
    cases kind <;> simp [children, lineMap_mul]

/-- A false P2 child always has the paired half on the two-parent patch. -/
theorem false_children_have_partners (a b c d : ℂ) (t : ℝ)
    (child : Triangle) (hc : child ∈ children ⟨false, a, b, c⟩ t) :
    ∃ partner, (partner ∈ children ⟨false, a, b, c⟩ t ∨
      partner ∈ children ⟨false, a, b, d⟩ t) ∧
      SameOrderedSeam child partner := by
  simp only [children, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · refine ⟨⟨true, lineMap b d t, lineMap a b t, b⟩, Or.inr ?_, ?_⟩
    · simp [children]
    · simp [SameOrderedSeam]
  · refine ⟨⟨false, c, a, lineMap b c t⟩, Or.inl ?_, ?_⟩
    · simp [children]
    · simp [SameOrderedSeam]
  · refine ⟨⟨false, lineMap a b t, a, lineMap b c t⟩, Or.inl ?_, ?_⟩
    · simp [children]
    · simp [SameOrderedSeam]

/-- The real and complex descriptions of the wheel rotation agree. -/
theorem ray_add_angle (radius x y : ℝ) :
    ray radius (x + y) = ray radius x * unit y := by
  simp [ray, unit]
  rw [show ((x : ℂ) + (y : ℂ)) * Complex.I =
      (x : ℂ) * Complex.I + (y : ℂ) * Complex.I by ring,
    Complex.exp_add]
  ring

theorem unit_pi_div_five : unit (Real.pi / 5) = ζ := by
  simp [unit, ζ]
  ring

theorem unit_add (x y : ℝ) : unit (x + y) = unit x * unit y := by
  simp [unit]
  rw [show ((x : ℂ) + (y : ℂ)) * Complex.I =
    (x : ℂ) * Complex.I + (y : ℂ) * Complex.I by ring,
    Complex.exp_add]

theorem unit_nat_mul (x : ℝ) (n : ℕ) : unit ((n : ℝ) * x) = unit x ^ n := by
  induction n with
  | zero => simp [unit]
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, unit_add, ih, pow_succ]

/-- The fifth power is the antipodal point. -/
theorem zeta_pow_five : ζ ^ 5 = -1 := by
  have h := unit_nat_mul (Real.pi / 5) 5
  rw [unit_pi_div_five] at h
  norm_num at h
  have ha : (5 : ℝ) * (Real.pi / 5) = Real.pi := by ring
  rw [ha, unit, Complex.exp_pi_mul_I] at h
  exact h.symm

/-- The primitive root satisfies `Φ₁₀`. -/
theorem zeta_cyclotomic_relation :
    ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1 = 0 := by
  have hfactor :
      (ζ + 1) * (ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1) = ζ ^ 5 + 1 := by
    ring
  have hnonzero : ζ + 1 ≠ 0 := by
    intro h
    have hneg : ζ = -1 := by linear_combination h
    have htwo : ζ ^ 2 = 1 := by rw [hneg]; ring
    exact zeta_isPrimitiveRoot.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) htwo
  have hright : ζ ^ 5 + 1 = 0 := by rw [zeta_pow_five]; ring
  have hz := hfactor
  rw [hright] at hz
  exact (mul_eq_zero.mp hz).resolve_left hnonzero

/-- The two conjugate root directions have golden-ratio sum. -/
theorem zeta_plus_inv :
    ζ + ζ⁻¹ = (Real.goldenRatio : ℂ) := by
  have hz : ζ = Complex.cos (Real.pi / 5 : ℂ) +
      Complex.sin (Real.pi / 5 : ℂ) * Complex.I := by
    rw [ζ]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 10 =
      (Real.pi / 5 : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I]
  have hzinv : ζ⁻¹ = Complex.cos (Real.pi / 5 : ℂ) -
      Complex.sin (Real.pi / 5 : ℂ) * Complex.I := by
    rw [ζ, ← Complex.exp_neg]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I / 10) =
      (-(Real.pi / 5) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hzinv, hz]
  have hc : Complex.cos (Real.pi / 5 : ℂ) =
      (Real.cos (Real.pi / 5) : ℂ) := by
    simpa using (Complex.ofReal_cos (Real.pi / 5)).symm
  have hs : Complex.sin (Real.pi / 5 : ℂ) =
      (Real.sin (Real.pi / 5) : ℂ) := by
    simpa using (Complex.ofReal_sin (Real.pi / 5)).symm
  rw [hc, hs]
  ring_nf
  have hreal : 2 * Real.cos (Real.pi * (1 / 5)) =
      1 / 2 + Real.sqrt 5 * (1 / 2) := by
    rw [show Real.pi * (1 / 5) = Real.pi / 5 by ring, Real.cos_pi_div_five]
    ring
  exact_mod_cast (by nlinarith [hreal] :
    Real.cos (Real.pi * (1 / 5)) * 2 = 1 / 2 + Real.sqrt 5 * (1 / 2))

theorem unit_two_pi_div_five : unit (2 * Real.pi / 5) = ζ ^ 2 := by
  rw [← unit_pi_div_five]
  simp [unit]
  rw [← Complex.exp_nat_mul]
  congr 1
  norm_num
  ring

theorem ray_advance (radius angle : ℝ) :
    ray radius (angle + 2 * Real.pi / 5) =
      ray radius angle * ζ ^ 2 := by
  rw [ray_add_angle, unit_two_pi_div_five]

/-- Adjacent non-closing P2 wheel sectors pair on the ordered seam. -/
theorem wheel_adjacent_seam (radius rotation : ℝ) (i : Fin 5)
    (hi : (i : ℕ) < 4) :
    let next : Fin 5 := ⟨(i : ℕ) + 1, by omega⟩
    SameOrderedSeam (wheelTriangle radius rotation i true)
      (wheelTriangle radius rotation next false) := by
  dsimp
  simp only [SameOrderedSeam, wheelTriangle, Bool.false_eq_true, reduceIte]
  have haxis :
      ray radius ((2 * Real.pi * (((i : ℕ) + 1 : ℕ) : ℝ)) / 5 + rotation) =
        ray radius ((2 * Real.pi * (i : ℝ)) / 5 + rotation) * ζ ^ 2 := by
    convert ray_advance radius ((2 * Real.pi * (i : ℝ)) / 5 + rotation) using 1 <;>
      push_cast <;> ring
  rw [haxis]
  have hζ : ζ ≠ 0 := zeta_isPrimitiveRoot.ne_zero (by norm_num)
  field_simp [hζ]
  simp

/-- The closing sectors also pair on the ordered seam. -/
theorem wheel_closing_seam (radius rotation : ℝ) :
    SameOrderedSeam (wheelTriangle radius rotation (4 : Fin 5) true)
      (wheelTriangle radius rotation (0 : Fin 5) false) := by
  simp only [SameOrderedSeam, wheelTriangle, Bool.false_eq_true, reduceIte]
  have hζ : ζ ≠ 0 := zeta_isPrimitiveRoot.ne_zero (by norm_num)
  have hz10 := zeta_wheel_closes
  have hu : unit (8 * (Real.pi / 5)) = ζ ^ 8 := by
    simpa [unit_pi_div_five] using unit_nat_mul (Real.pi / 5) 8
  have haxis :
      ray radius ((2 * Real.pi * (4 : ℝ)) / 5 + rotation) =
        ray radius rotation * ζ ^ 8 := by
    have h := ray_add_angle radius rotation (8 * (Real.pi / 5))
    rw [hu] at h
    convert h using 1 <;> ring
  have hp : ζ ^ 9 = ζ⁻¹ := by
    calc
      ζ ^ 9 = ζ ^ 9 * 1 := by ring
      _ = ζ ^ 9 * (ζ * ζ⁻¹) := by rw [mul_inv_cancel₀ hζ]
      _ = ζ ^ 10 * ζ⁻¹ := by ring
      _ = ζ⁻¹ := by rw [hz10]; ring
  constructor
  · trivial
  constructor
  · trivial
  have hend : ζ ^ 8 * ζ = ζ⁻¹ := by
    simpa [pow_succ] using hp
  norm_num at ⊢
  rw [haxis, mul_assoc, hend]

/-- The short side of the unit wheel is the inverse-golden-ratio multiple
    of the long side. -/
theorem inverse_golden_ratio_square :
    Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ = 1 := by
  have hs : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 :=
    Real.goldenRatio_sq
  have hz : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  calc
    Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ =
        (Real.goldenRatio + 1) / Real.goldenRatio ^ 2 := by
          field_simp [hz]
          ring
    _ = 1 := by rw [← hs]; field_simp [hz]

end TessellaComplex.P2
