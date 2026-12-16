module

public import Tessella.Proofs.Lattices.E8.ElserSloane.Delone
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Explicit covering bounds by rounding in the Minkowski embedding -/

public section

namespace Tessella.Exact.ElserSloane

open Matrix

theorem golden_bounds : 1 < ZPhi.golden ∧ ZPhi.golden < 2 := by
  have hs : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg _
  unfold ZPhi.golden
  constructor <;> nlinarith

/-- Round a prescribed physical value while keeping its conjugate uniformly bounded. -/
@[expose] noncomputable def roundScalar (v : ℝ) : ZPhi :=
  ⟨⌊(ZPhi.golden - 1) * (v / √5)⌋, ⌊v / √5⌋⟩

theorem roundScalar_bounds (v : ℝ) :
    |ZPhi.toReal (roundScalar v) - v| < 3 ∧
      |ZPhi.toConjugateReal (roundScalar v)| < 2 := by
  let b := v / √5
  let a := (ZPhi.golden - 1) * b
  have ha0 := Int.floor_le a
  have ha1 := Int.lt_floor_add_one a
  have hb0 := Int.floor_le b
  have hb1 := Int.lt_floor_add_one b
  have hg := golden_bounds
  have hab : a + ZPhi.golden * b = v := by
    dsimp [a, b]
    have h : 2 * ZPhi.golden - 1 = √5 := by unfold ZPhi.golden; ring
    have hs : (√5 : ℝ) ≠ 0 := by positivity
    rw [show (ZPhi.golden - 1) * (v / √5) + ZPhi.golden * (v / √5) =
      (2 * ZPhi.golden - 1) * (v / √5) by ring, h]
    field_simp
  have hab' : a + (1 - ZPhi.golden) * b = 0 := by dsimp [a]; ring
  have hmul := mul_lt_mul_of_pos_left (show b - 1 < (⌊b⌋ : ℝ) by linarith)
    (show 0 < ZPhi.golden by linarith)
  have hmul' := mul_le_mul_of_nonneg_left hb0 (show 0 ≤ ZPhi.golden by linarith)
  have hconj0 := mul_nonneg (show 0 ≤ ZPhi.golden - 1 by linarith)
    (show 0 ≤ b - (⌊b⌋ : ℝ) by linarith)
  have hconj1 := mul_lt_mul_of_pos_left (show b - (⌊b⌋ : ℝ) < 1 by linarith)
    (show 0 < ZPhi.golden - 1 by linarith)
  simp only [ZPhi.toConjugateReal, ZPhi.toReal_conj]
  simp only [ZPhi.toReal, roundScalar]
  change |(⌊a⌋ : ℝ) + (⌊b⌋ : ℝ) * ZPhi.golden - v| < 3 ∧
    |(⌊a⌋ : ℝ) + (⌊b⌋ : ℝ) * (1 - ZPhi.golden)| < 2
  constructor <;> apply abs_lt.mpr <;> constructor <;> nlinarith

@[expose] noncomputable def realPlace (t a b c d : ℝ) : Quaternion ℝ :=
  ⟨a + c / 2 + (1 - t) * d / 2, b + c / 2 + t * d / 2, c / 2, (c + d) / 2⟩

theorem realPlace_sub (t a b c d e f g h : ℝ) :
    realPlace t a b c d - realPlace t e f g h =
      realPlace t (a - e) (b - f) (c - g) (d - h) := by
  apply Quaternion.ext
  all_goals simp only [realPlace, QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
    QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub]
  all_goals ring

theorem norm_realPlace_le (t a b c d : ℝ) (ht : t ^ 2 = t + 1) :
    ‖realPlace t a b c d‖ ≤ |a| + |b| + |c| + |d| := by
  let e0 := realPlace t 1 0 0 0
  let e1 := realPlace t 0 1 0 0
  let e2 := realPlace t 0 0 1 0
  let e3 := realPlace t 0 0 0 1
  have h0 : ‖e0‖ = 1 := by
    have h : Quaternion.normSq e0 = 1 := by norm_num [e0, realPlace, Quaternion.normSq_def']
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    nlinarith [norm_nonneg e0]
  have h1 : ‖e1‖ = 1 := by
    have h : Quaternion.normSq e1 = 1 := by norm_num [e1, realPlace, Quaternion.normSq_def']
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    nlinarith [norm_nonneg e1]
  have h2 : ‖e2‖ = 1 := by
    have h : Quaternion.normSq e2 = 1 := by norm_num [e2, realPlace, Quaternion.normSq_def']
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    nlinarith [norm_nonneg e2]
  have h3 : ‖e3‖ = 1 := by
    have h : Quaternion.normSq e3 = 1 := by
      simp only [e3, realPlace, Quaternion.normSq_def']
      nlinarith [ht]
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    nlinarith [norm_nonneg e3]
  have he : realPlace t a b c d = a • e0 + b • e1 + c • e2 + d • e3 := by
    apply Quaternion.ext
    all_goals simp only [realPlace, e0, e1, e2, e3, QuaternionAlgebra.re_add,
      QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
      QuaternionAlgebra.imK_smul, smul_eq_mul]
    all_goals ring
  rw [he]
  calc
    _ ≤ ‖a • e0‖ + ‖b • e1‖ + ‖c • e2‖ + ‖d • e3‖ :=
      (norm_add_le _ _).trans (by
        linarith [norm_add_le (a • e0 + b • e1) (c • e2),
          norm_add_le (a • e0) (b • e1)])
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, h0, h1, h2, h3, mul_one]

theorem physical_realPlace (x : Icosian) :
    Icosian.toQuaternion x = realPlace ZPhi.golden
      (ZPhi.toReal x.coeff.c0) (ZPhi.toReal x.coeff.c1)
      (ZPhi.toReal x.coeff.c2) (ZPhi.toReal x.coeff.c3) := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  apply Quaternion.ext
  all_goals simp only [Icosian.toQuaternion, Icosian.numerator, realPlace, ZPhi.toReal_add',
    ZPhi.toReal_sub', ZPhi.toReal_mul', ZPhi.toReal_one, ZPhi.toReal_phi,
    ZPhi.toReal_ofInt, Int.cast_ofNat]
  all_goals ring

theorem internal_realPlace (x : Icosian) :
    internalQuaternion x = realPlace (1 - ZPhi.golden)
      (ZPhi.toConjugateReal x.coeff.c0) (ZPhi.toConjugateReal x.coeff.c1)
      (ZPhi.toConjugateReal x.coeff.c2) (ZPhi.toConjugateReal x.coeff.c3) := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  apply Quaternion.ext
  all_goals simp only [internalQuaternion, Icosian.numerator, realPlace,
    ZPhi.toConjugateReal_add', toConjugateReal_sub, ZPhi.toConjugateReal_mul',
    toConjugateReal_one, toConjugateReal_phi, toConjugateReal_ofInt, Int.cast_ofNat]
  all_goals ring

/-- Round an arbitrary physical target in the eight-dimensional Minkowski basis. -/
@[expose] noncomputable def roundIcosian (p : Quaternion ℝ) : Icosian :=
  let c := 2 * p.imJ
  let d := 2 * (p.imK - p.imJ)
  let a := p.re - c / 2 - (1 - ZPhi.golden) * d / 2
  let b := p.imI - c / 2 - ZPhi.golden * d / 2
  ⟨⟨roundScalar a, roundScalar b, roundScalar c, roundScalar d⟩⟩

theorem roundIcosian_bounds (p : Quaternion ℝ) :
    dist (Icosian.toQuaternion (roundIcosian p)) p < 12 ∧
      ‖internalQuaternion (roundIcosian p)‖ < 8 := by
  let c := 2 * p.imJ
  let d := 2 * (p.imK - p.imJ)
  let a := p.re - c / 2 - (1 - ZPhi.golden) * d / 2
  let b := p.imI - c / 2 - ZPhi.golden * d / 2
  have he : realPlace ZPhi.golden a b c d = p := by
    apply Quaternion.ext
    all_goals simp only [realPlace, a, b, c, d]
    all_goals ring
  have ha := roundScalar_bounds a
  have hb := roundScalar_bounds b
  have hc := roundScalar_bounds c
  have hd := roundScalar_bounds d
  have hconj : (1 - ZPhi.golden) ^ 2 = (1 - ZPhi.golden) + 1 := by
    nlinarith [ZPhi.golden_sq]
  constructor
  · rw [dist_eq_norm, physical_realPlace]
    conv_lhs => arg 1; arg 2; rw [← he]
    rw [realPlace_sub]
    have h := norm_realPlace_le ZPhi.golden
      (ZPhi.toReal (roundScalar a) - a) (ZPhi.toReal (roundScalar b) - b)
      (ZPhi.toReal (roundScalar c) - c) (ZPhi.toReal (roundScalar d) - d) ZPhi.golden_sq
    change ‖realPlace ZPhi.golden
      (ZPhi.toReal (roundScalar a) - a) (ZPhi.toReal (roundScalar b) - b)
      (ZPhi.toReal (roundScalar c) - c) (ZPhi.toReal (roundScalar d) - d)‖ < 12
    linarith [ha.1, hb.1, hc.1, hd.1]
  · rw [internal_realPlace]
    have h := norm_realPlace_le (1 - ZPhi.golden)
      (ZPhi.toConjugateReal (roundScalar a)) (ZPhi.toConjugateReal (roundScalar b))
      (ZPhi.toConjugateReal (roundScalar c)) (ZPhi.toConjugateReal (roundScalar d)) hconj
    change ‖realPlace (1 - ZPhi.golden)
      (ZPhi.toConjugateReal (roundScalar a)) (ZPhi.toConjugateReal (roundScalar b))
      (ZPhi.toConjugateReal (roundScalar c)) (ZPhi.toConjugateReal (roundScalar d))‖ < 8
    linarith [ha.2, hb.2, hc.2, hd.2]

theorem quaternionVector_dot (a b : Quaternion ℝ) :
    quaternionVector a ⬝ᵥ quaternionVector b = inner ℝ a b := by
  simp only [quaternionVector, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Quaternion.inner_def,
    Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

theorem unit_internal_norm (u : Icosian) (hu : u ∈ Icosian.units) :
    ‖internalQuaternion u‖ = 1 := by
  have h : Quaternion.normSq (internalQuaternion u) = 1 := by
    rw [internalQuaternion_normSq, Icosian.units_norm u hu, toConjugateReal_one]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (internalQuaternion u)]

theorem accepted_of_internal_norm_lt (radius : ZPhi) (x : Icosian)
    (hx : ‖internalQuaternion x‖ < ZPhi.toReal radius) : accepted radius x = true := by
  apply (accepted_iff _ _).mpr
  intro normal hn
  rw [← Icosian.unit_decoding] at hn
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hn
  rw [internalPoint_eq_quaternionVector, internalNormal_eq_quaternionVector, quaternionVector_dot]
  have h := real_inner_le_norm (internalQuaternion x) (internalQuaternion u)
  rw [unit_internal_norm u hu, mul_one] at h
  exact h.trans_lt hx

theorem internalQuaternion_scale_phi (x : Icosian) :
    internalQuaternion (Icosian.scale ZPhi.phi x) =
      (1 - ZPhi.golden) • internalQuaternion x := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  apply Quaternion.ext
  all_goals simp only [internalQuaternion, Icosian.numerator, Icosian.scale, Phi4.scale,
    ZPhi.toConjugateReal_add', toConjugateReal_sub, ZPhi.toConjugateReal_mul',
    toConjugateReal_phi, toConjugateReal_one, toConjugateReal_ofInt,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul]
  all_goals ring

theorem physical_inflate (n : ℕ) (x : Icosian) :
    Icosian.toQuaternion (inflate n x) = ZPhi.golden ^ n • Icosian.toQuaternion x := by
  induction n with
  | zero => simp only [inflate, pow_zero, one_smul]
  | succ n ih =>
    rw [inflate, Icosian.toQuaternion_scale, ZPhi.toReal_phi, ih, smul_smul, pow_succ]
    rw [mul_comm]

theorem internal_inflate_norm (n : ℕ) (x : Icosian) :
    ‖internalQuaternion (inflate n x)‖ =
      (ZPhi.golden - 1) ^ n * ‖internalQuaternion x‖ := by
  induction n with
  | zero => simp only [inflate, pow_zero, one_mul]
  | succ n ih =>
    rw [inflate, internalQuaternion_scale_phi, norm_smul, Real.norm_eq_abs,
      abs_of_neg (by linarith [golden_bounds.1]), ih, pow_succ]
    ring

theorem contraction_even (n : ℕ) :
    (ZPhi.golden - 1) ^ (2 * n) * ((n : ℝ) + 1) ≤ 1 := by
  have ht : 0 ≤ ZPhi.golden - 1 := by linarith [golden_bounds.1]
  have hhalf : (ZPhi.golden - 1) ^ 2 ≤ 1 / 2 := by
    have hs : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs0 := Real.sqrt_nonneg (5 : ℝ)
    have hg : (3 / 2 : ℝ) < ZPhi.golden := by unfold ZPhi.golden; nlinarith
    nlinarith [ZPhi.golden_sq]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    push_cast
    calc
      _ = (ZPhi.golden - 1) ^ (2 * n) *
          ((ZPhi.golden - 1) ^ 2 * ((n : ℝ) + 2)) := by ring
      _ ≤ (ZPhi.golden - 1) ^ (2 * n) * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
          (pow_nonneg ht _)
      _ ≤ 1 := ih

/-- A conservative explicit depth, avoiding logarithms and a noncomputable search. -/
@[expose] noncomputable def coverDepth (radius : ZPhi) : ℕ :=
  2 * (⌈8 / ZPhi.toReal radius⌉.toNat + 1)

@[expose] noncomputable def coveringRadius (radius : ZPhi) : ℝ :=
  12 * ZPhi.golden ^ coverDepth radius

theorem coverDepth_contracts (radius : ZPhi) (hr : 0 < ZPhi.toReal radius) :
    8 * (ZPhi.golden - 1) ^ coverDepth radius < ZPhi.toReal radius := by
  let n := ⌈8 / ZPhi.toReal radius⌉.toNat + 1
  have hceil := Int.le_ceil (8 / ZPhi.toReal radius)
  have hnat : (⌈8 / ZPhi.toReal radius⌉ : ℝ) ≤
      (⌈8 / ZPhi.toReal radius⌉.toNat : ℝ) := by
    exact_mod_cast Int.self_le_toNat ⌈8 / ZPhi.toReal radius⌉
  have hlarge : 8 < ZPhi.toReal radius * ((n : ℝ) + 1) := by
    have h := (div_le_iff₀ hr).mp (hceil.trans hnat)
    dsimp [n]
    push_cast
    nlinarith
  have hc := contraction_even n
  have hp : 0 ≤ (ZPhi.golden - 1) ^ (2 * n) := by
    have := golden_bounds.1
    positivity
  change 8 * (ZPhi.golden - 1) ^ (2 * n) < ZPhi.toReal radius
  have hn : 0 < (n : ℝ) + 1 := by positivity
  nlinarith [mul_nonneg (show 0 ≤ ZPhi.toReal radius by linarith)
    (show 0 ≤ 1 - (ZPhi.golden - 1) ^ (2 * n) * ((n : ℝ) + 1) by linarith)]

theorem coveringRadius_pos (radius : ZPhi) : 0 < coveringRadius radius := by
  unfold coveringRadius
  have := golden_bounds.1
  positivity

/-- Every physical point is within an explicit radius of an accepted icosian. -/
theorem relative_denseness (radius : ZPhi) (hr : 0 < ZPhi.toReal radius)
    (p : Quaternion ℝ) : ∃ q ∈ pointSet radius, dist q p < coveringRadius radius := by
  let n := coverDepth radius
  let s := ZPhi.golden ^ n
  have hs : 0 < s := by dsimp [s]; have := golden_bounds.1; positivity
  let x := roundIcosian (s⁻¹ • p)
  have hb := roundIcosian_bounds (s⁻¹ • p)
  refine ⟨Icosian.toQuaternion (inflate n x), ⟨inflate n x, ?_, rfl⟩, ?_⟩
  · apply accepted_of_internal_norm_lt
    rw [internal_inflate_norm]
    have hc := coverDepth_contracts radius hr
    have hpow : 0 < (ZPhi.golden - 1) ^ n := by have := golden_bounds.1; positivity
    have h := mul_lt_mul_of_pos_left hb.2 hpow
    exact h.trans (by simpa only [n, mul_comm] using hc)
  · rw [physical_inflate, dist_eq_norm]
    have he : s • Icosian.toQuaternion x - p =
        s • (Icosian.toQuaternion x - s⁻¹ • p) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hs), one_smul]
    change ‖s • Icosian.toQuaternion x - p‖ < 12 * s
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have h := mul_lt_mul_of_pos_left hb.1 hs
    rw [dist_eq_norm] at h
    simpa only [mul_comm] using h

end Tessella.Exact.ElserSloane
