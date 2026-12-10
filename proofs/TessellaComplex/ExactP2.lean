module

public import TessellaComplex.Zeta10
public import TessellaExact.P2

/-!
# Exact P2 correspondence

This module proves that the executable `TessellaExact.P2` generator maps to
the Complex P2 model through the single `Zeta10 →+* ℂ` ring homomorphism.
-/

@[expose] public section

namespace TessellaComplex.ExactP2

open TessellaExact
open TessellaComplex.P2

/-- Interpret an exact half in the ideal Complex P2 model. -/
noncomputable def toHalf (half : TessellaExact.P2.Half) : TessellaComplex.P2.Triangle :=
  ⟨half.kind, Zeta10.toComplexHom half.a, Zeta10.toComplexHom half.b,
    Zeta10.toComplexHom half.c⟩

/-- The exact split parameter is the inverse golden ratio. -/
theorem toComplex_inverseGoldenRatio :
    Zeta10.toComplexHom TessellaExact.P2.inverseGoldenRatio =
      (Real.goldenRatio⁻¹ : ℂ) := by
  rw [TessellaExact.P2.inverseGoldenRatio]
  rw [map_sub, map_add]
  have hpow : Zeta10.toComplexHom (Zeta10.pow Zeta10.zeta 9) = ζ ^ 9 :=
    by
      have h := Zeta10.toComplexHom_pow Zeta10.zeta 9
      rw [Zeta10.toComplexHom_zeta] at h
      exact h
  rw [hpow, Zeta10.toComplexHom_zeta, Zeta10.toComplexHom_one]
  have hzinv : ζ ^ 9 = ζ⁻¹ := by
    calc
      ζ ^ 9 = ζ ^ 9 * 1 := by ring
      _ = ζ ^ 9 * (ζ * ζ⁻¹) := by rw [mul_inv_cancel₀
          (zeta_isPrimitiveRoot.ne_zero (by norm_num))]
      _ = ζ ^ 10 * ζ⁻¹ := by ring
      _ = ζ⁻¹ := by rw [zeta_wheel_closes]; ring
  rw [hzinv, zeta_plus_inv]
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 :=
    Real.goldenRatio_sq
  have hreal : Real.goldenRatio - 1 = Real.goldenRatio⁻¹ := by
    rw [inv_eq_one_div]
    apply (eq_div_iff hφ).2
    nlinarith [hsq]
  exact_mod_cast hreal

/-- Exact interpolation maps through the ring homomorphism. -/
theorem toComplex_lineMap (a b : Zeta10) :
    Zeta10.toComplexHom (TessellaExact.P2.lineMap a b) =
      TessellaComplex.P2.lineMap (Zeta10.toComplexHom a) (Zeta10.toComplexHom b)
        Real.goldenRatio⁻¹ := by
  simp only [TessellaExact.P2.lineMap]
  rw [map_add, map_mul, map_mul, map_sub, Zeta10.toComplexHom_one,
    toComplex_inverseGoldenRatio]
  simp [TessellaComplex.P2.lineMap]

/-- One exact P2 substitution step is exactly the Complex branch. -/
theorem children_correspond (half : TessellaExact.P2.Half) :
    (TessellaExact.P2.children half).map toHalf =
      TessellaComplex.P2.children (toHalf half) Real.goldenRatio⁻¹ := by
  cases half with
  | mk kind a b c =>
    cases kind <;>
      simp [TessellaExact.P2.children, TessellaComplex.P2.children, toHalf,
        toComplex_lineMap]

/-- `ℤ[ζ₁₀]` wheel axes are powers of the Complex root. -/
theorem wheel_axis (radius : Int) (i : Nat) :
    Zeta10.toComplexHom
      (Zeta10.scale (Zeta10.pow Zeta10.zeta (2 * i)) radius) =
        ray (radius : ℝ) (2 * Real.pi * (i : ℝ) / 5) := by
  have hscale : Zeta10.scale (Zeta10.pow Zeta10.zeta (2 * i)) radius =
      Zeta10.mul (Zeta10.ofInt radius) (Zeta10.pow Zeta10.zeta (2 * i)) := by
    let p := Zeta10.pow Zeta10.zeta (2 * i)
    cases p
    apply Zeta10.ext <;> simp [Zeta10.scale, Zeta10.ofInt, Zeta10.mul]
  rw [hscale]
  have hr := Zeta10.toComplexHom_ofInt radius
  have hp := Zeta10.toComplexHom_powRaw Zeta10.zeta (2 * i)
  rw [Zeta10.toComplexHom_mulRaw, hr, hp, Zeta10.toComplexHom_zeta]
  have hu : unit (2 * Real.pi * (i : ℝ) / 5) = ζ ^ (2 * i) := by
    rw [show 2 * Real.pi * (i : ℝ) / 5 =
      ((2 * i : ℕ) : ℝ) * (Real.pi / 5) by push_cast; ring,
      unit_nat_mul, unit_pi_div_five]
  simp [ray, hu]

/-- One exact wheel seed agrees with the Complex wheel seed. -/
theorem wheelHalf_correspond (radius : Int) (i : Fin 5) (positive : Bool) :
    toHalf (TessellaExact.P2.wheelHalf radius i positive) =
      wheelTriangle (radius : ℝ) 0 i positive := by
  have hzeta : Zeta10.toComplexHom (Zeta10.pow Zeta10.zeta 9) = ζ⁻¹ := by
    have hp := Zeta10.toComplexHom_pow Zeta10.zeta 9
    rw [Zeta10.toComplexHom_zeta] at hp
    calc
      Zeta10.toComplexHom (Zeta10.pow Zeta10.zeta 9) = ζ ^ 9 := hp
      _ = ζ⁻¹ := by
        calc
          ζ ^ 9 = ζ ^ 9 * 1 := by ring
          _ = ζ ^ 9 * (ζ * ζ⁻¹) := by rw [mul_inv_cancel₀
              (zeta_isPrimitiveRoot.ne_zero (by norm_num))]
          _ = ζ ^ 10 * ζ⁻¹ := by ring
          _ = ζ⁻¹ := by rw [zeta_wheel_closes]; ring
  cases positive
  · simp [TessellaExact.P2.wheelHalf, toHalf, wheelTriangle, wheel_axis, hzeta,
      Zeta10.toComplexHom_zero, Zeta10.toComplexHom.map_mul]
  · simp [TessellaExact.P2.wheelHalf, toHalf, wheelTriangle, wheel_axis,
      Zeta10.toComplexHom_zeta, Zeta10.toComplexHom_zero,
      Zeta10.toComplexHom.map_mul]

/-- Natural-indexed wrapper for the concrete executable wheel. -/
theorem wheelHalf_correspond_nat (radius : Int) (i : Nat) (hi : i < 5)
    (positive : Bool) :
    toHalf (TessellaExact.P2.wheelHalf radius i positive) =
      wheelTriangle (radius : ℝ) 0 ⟨i, hi⟩ positive :=
  wheelHalf_correspond radius ⟨i, hi⟩ positive

/-- The ideal Complex counterpart of the executable five-axis seed list. -/
noncomputable def modelWheel (radius : ℝ) : List Triangle :=
  [wheelTriangle radius 0 ⟨0, by norm_num⟩ true,
    wheelTriangle radius 0 ⟨0, by norm_num⟩ false,
    wheelTriangle radius 0 ⟨1, by norm_num⟩ true,
    wheelTriangle radius 0 ⟨1, by norm_num⟩ false,
    wheelTriangle radius 0 ⟨2, by norm_num⟩ true,
    wheelTriangle radius 0 ⟨2, by norm_num⟩ false,
    wheelTriangle radius 0 ⟨3, by norm_num⟩ true,
    wheelTriangle radius 0 ⟨3, by norm_num⟩ false,
    wheelTriangle radius 0 ⟨4, by norm_num⟩ true,
    wheelTriangle radius 0 ⟨4, by norm_num⟩ false]

/-- The exact P2 seed list maps to the Complex wheel. -/
theorem initialWheel_correspond (radius : Int) :
    (TessellaExact.P2.initialWheel radius).map toHalf =
      modelWheel (radius : ℝ) := by
  simp only [TessellaExact.P2.initialWheel, modelWheel, List.map_cons, List.map_nil]
  rw [wheelHalf_correspond_nat radius 0 (by norm_num) true,
    wheelHalf_correspond_nat radius 0 (by norm_num) false,
    wheelHalf_correspond_nat radius 1 (by norm_num) true,
    wheelHalf_correspond_nat radius 1 (by norm_num) false,
    wheelHalf_correspond_nat radius 2 (by norm_num) true,
    wheelHalf_correspond_nat radius 2 (by norm_num) false,
    wheelHalf_correspond_nat radius 3 (by norm_num) true,
    wheelHalf_correspond_nat radius 3 (by norm_num) false,
    wheelHalf_correspond_nat radius 4 (by norm_num) true,
    wheelHalf_correspond_nat radius 4 (by norm_num) false]

/-- One executable subdivision level maps to one Complex subdivision level. -/
theorem subdivide_correspond (halves : List TessellaExact.P2.Half) :
    (TessellaExact.P2.subdivide halves).map toHalf =
      (halves.map toHalf).flatMap (fun tri =>
        TessellaComplex.P2.children tri Real.goldenRatio⁻¹) := by
  induction halves with
  | nil => rfl
  | cons half rest ih =>
      simp only [TessellaExact.P2.subdivide, List.flatMap_cons, List.map_append]
      rw [children_correspond]
      change children (toHalf half) Real.goldenRatio⁻¹ ++
          (TessellaExact.P2.subdivide rest).map toHalf =
        children (toHalf half) Real.goldenRatio⁻¹ ++
          (rest.map toHalf).flatMap
            (fun tri => TessellaComplex.P2.children tri Real.goldenRatio⁻¹)
      rw [ih]

/-- Recursive ideal subdivision used by the correspondence statement. -/
noncomputable def modelHalves (radius : ℝ) : Nat → List Triangle
  | 0 => modelWheel radius
  | n + 1 => (modelHalves radius n).flatMap
      (fun tri => TessellaComplex.P2.children tri Real.goldenRatio⁻¹)

/-- Every finite exact executable half agrees through the ring homomorphism
    with the recursive Complex P2 model. -/
theorem generateHalves_correspond (radius : Int) (depth : Nat) :
    (TessellaExact.P2.generateHalves radius depth).map toHalf =
      modelHalves (radius : ℝ) depth := by
  induction depth with
  | zero =>
      simpa [TessellaExact.P2.generateHalves, modelHalves] using
        initialWheel_correspond radius
  | succ depth ih =>
      rw [TessellaExact.P2.generateHalves, modelHalves, subdivide_correspond, ih]

end TessellaComplex.ExactP2
