module

public import TessellaExact.Icosians
public import TessellaProofs.E8.Lattice
public import TessellaProofs.Core.QuadraticInt
public import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.Ring

/-!
# The real interpretation of the icosian order

The order basis uses `ZPhi = Z[phi]`, while ambient quaternion coordinates
are half-integral. The weighted E8 metric is distinct from the ordinary
field trace of the quaternion norm.
-/

public section

namespace TessellaExact.ZPhi

@[ext] theorem ext {x y : ZPhi} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

@[expose] noncomputable def golden : ℝ := (1 + √5) / 2

theorem golden_sq : golden ^ 2 = golden + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold golden
  nlinarith

@[expose] noncomputable def toReal (x : ZPhi) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * golden

@[simp] theorem toReal_zero : toReal zero = 0 := by simp [toReal, zero]
@[simp] theorem toReal_one : toReal one = 1 := by simp [toReal, one]
@[simp] theorem toReal_phi : toReal phi = golden := by simp [toReal, phi]
@[simp] theorem toReal_ofInt (n : Int) : toReal (ofInt n) = n := by simp [toReal, ofInt]

@[simp] theorem toReal_add (x y : ZPhi) :
    toReal (add x y) = toReal x + toReal y := by
  cases x; cases y
  simp only [toReal, add, Int.cast_add]
  ring

@[simp] theorem toReal_neg (x : ZPhi) : toReal (neg x) = -toReal x := by
  cases x
  simp only [toReal, neg, Int.cast_neg]
  ring

@[simp] theorem toReal_sub (x y : ZPhi) :
    toReal (sub x y) = toReal x - toReal y := by
  simp only [sub, toReal_add, toReal_neg, sub_eq_add_neg]

@[simp] theorem toReal_mul (x y : ZPhi) :
    toReal (mul x y) = toReal x * toReal y := by
  cases x with | mk xa xb =>
    cases y with | mk ya yb =>
      simp only [toReal, mul, Int.cast_add, Int.cast_mul]
      linear_combination -(xb : ℝ) * (yb : ℝ) * golden_sq

theorem toReal_injective : Function.Injective toReal := by
  intro x y h
  have h' : QuadraticInt.toReal (⟨2*x.a+x.b, x.b⟩ : QuadraticInt 5) =
      QuadraticInt.toReal (⟨2*y.a+y.b, y.b⟩ : QuadraticInt 5) := by
    simp only [QuadraticInt.toReal, toReal, golden] at *
    push_cast
    linarith
  have hi := QuadraticInt.toReal_injective_of_irrational
    (by simpa using (show Nat.Prime 5 by decide).irrational_sqrt) h'
  have hb := congrArg QuadraticInt.b hi
  have ha := congrArg QuadraticInt.a hi
  simp only at ha hb
  apply ext <;> omega

@[simp] theorem toReal_conj (x : ZPhi) :
    toReal (conj x) = (x.a : ℝ) + (x.b : ℝ) * (1 - golden) := by
  cases x
  simp only [toReal, conj, Int.cast_add, Int.cast_neg]
  ring

@[expose] noncomputable def toConjugateReal (x : ZPhi) : ℝ := toReal (conj x)

theorem toConjugateReal_add (x y : ZPhi) :
    toConjugateReal (add x y) = toConjugateReal x + toConjugateReal y := by
  cases x; cases y
  simp only [toConjugateReal, toReal_conj, add, Int.cast_add]
  ring

theorem toConjugateReal_sub (x y : ZPhi) :
    toConjugateReal (sub x y) = toConjugateReal x - toConjugateReal y := by
  cases x; cases y
  simp only [toConjugateReal, toReal_conj, sub, add, neg, Int.cast_add, Int.cast_neg]
  ring

theorem toConjugateReal_mul (x y : ZPhi) :
    toConjugateReal (mul x y) = toConjugateReal x * toConjugateReal y := by
  cases x with | mk xa xb =>
    cases y with | mk ya yb =>
      simp only [toConjugateReal, toReal_conj, mul, Int.cast_add, Int.cast_mul]
      linear_combination -(xb : ℝ) * (yb : ℝ) * golden_sq

theorem toConjugateReal_add' (x y : ZPhi) :
    toConjugateReal (x + y) = toConjugateReal x + toConjugateReal y :=
  toConjugateReal_add x y

theorem toConjugateReal_mul' (x y : ZPhi) :
    toConjugateReal (x * y) = toConjugateReal x * toConjugateReal y :=
  toConjugateReal_mul x y

/-- The E8 weights extract twice the constant coefficient, not the field trace. -/
theorem weighted_trace (x : ZPhi) :
    (1 - 1 / √5) * toReal x + (1 + 1 / √5) * toConjugateReal x = 2 * (x.a : ℝ) := by
  have hn : (√5 : ℝ) ≠ 0 := by positivity
  cases x with | mk a b =>
    simp only [toConjugateReal, toReal, conj, golden, Int.cast_add, Int.cast_neg]
    field_simp
    ring

theorem toReal_add' (x y : ZPhi) : toReal (x + y) = toReal x + toReal y :=
  toReal_add x y

theorem toReal_sub' (x y : ZPhi) : toReal (x - y) = toReal x - toReal y :=
  toReal_sub x y

theorem toReal_mul' (x y : ZPhi) : toReal (x * y) = toReal x * toReal y :=
  toReal_mul x y

theorem toReal_neg' (x : ZPhi) : toReal (-x) = -toReal x :=
  toReal_neg x

theorem toReal_zero' : toReal (0 : ZPhi) = 0 := toReal_zero

theorem add_a (x y : ZPhi) : (x + y).a = x.a + y.a := rfl
theorem add_b (x y : ZPhi) : (x + y).b = x.b + y.b := rfl
theorem sub_a (x y : ZPhi) : (x - y).a = x.a + -y.a := rfl
theorem sub_b (x y : ZPhi) : (x - y).b = x.b + -y.b := rfl
theorem mul_a (x y : ZPhi) : (x * y).a = x.a * y.a + x.b * y.b := rfl
theorem mul_b (x y : ZPhi) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

end TessellaExact.ZPhi

namespace TessellaExact.Icosian

open Matrix

theorem phi4_ext {x y : Phi4} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y
  cases h0; cases h1; cases h2; cases h3
  rfl

theorem numerator_mul (x y : Icosian) :
    Phi4.scale (ZPhi.ofInt 2) (numerator (mul x y)) =
      Phi4.quaternionMul (numerator x) (numerator y) := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  rcases y with ⟨⟨e, f, g, h⟩⟩
  apply phi4_ext
  all_goals apply ZPhi.toReal_injective
  all_goals simp only [numerator, mul, Phi4.scale, Phi4.quaternionMul, ZPhi.toReal_add',
    ZPhi.toReal_sub', ZPhi.toReal_mul', ZPhi.toReal_phi,
    ZPhi.toReal_one, ZPhi.toReal_ofInt, Int.cast_ofNat]
  all_goals ring_nf
  all_goals simp only [ZPhi.golden_sq]
  all_goals ring

/-- The normalized physical quaternion, before the Euclidean E8 rescaling. -/
@[expose] noncomputable def toQuaternion (x : Icosian) : Quaternion ℝ :=
  let q := numerator x
  ⟨ZPhi.toReal q.c0 / 2, ZPhi.toReal q.c1 / 2,
    ZPhi.toReal q.c2 / 2, ZPhi.toReal q.c3 / 2⟩

theorem toQuaternion_add (x y : Icosian) :
    toQuaternion (add x y) = toQuaternion x + toQuaternion y := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  rcases y with ⟨⟨e, f, g, h⟩⟩
  apply Quaternion.ext
  all_goals simp only [toQuaternion, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, numerator, add, Phi4.add,
    ZPhi.toReal_add', ZPhi.toReal_sub', ZPhi.toReal_mul', ZPhi.toReal_phi,
    ZPhi.toReal_one, ZPhi.toReal_ofInt, Int.cast_ofNat]
  all_goals ring

theorem toQuaternion_scale (s : ZPhi) (x : Icosian) :
    toQuaternion (scale s x) = ZPhi.toReal s • toQuaternion x := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  apply Quaternion.ext
  all_goals simp only [toQuaternion, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, numerator, scale, Phi4.scale,
    ZPhi.toReal_add', ZPhi.toReal_sub', ZPhi.toReal_mul', ZPhi.toReal_phi,
    ZPhi.toReal_one, ZPhi.toReal_ofInt, Int.cast_ofNat, smul_eq_mul]
  all_goals ring

theorem toQuaternion_mul (x y : Icosian) :
    toQuaternion (mul x y) = toQuaternion x * toQuaternion y := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  rcases y with ⟨⟨e, f, g, h⟩⟩
  apply Quaternion.ext
  all_goals simp only [toQuaternion, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, numerator, mul, ZPhi.toReal_add',
    ZPhi.toReal_sub', ZPhi.toReal_mul', ZPhi.toReal_phi, ZPhi.toReal_one,
    ZPhi.toReal_ofInt, Int.cast_ofNat]
  all_goals ring_nf
  all_goals simp only [ZPhi.golden_sq]
  all_goals ring

theorem toQuaternion_injective : Function.Injective toQuaternion := by
  intro x y heq
  rcases x with ⟨⟨a, b, c, d⟩⟩
  rcases y with ⟨⟨e, f, g, h⟩⟩
  have h0 := congrArg QuaternionAlgebra.re heq
  have h1 := congrArg QuaternionAlgebra.imI heq
  have h2 := congrArg QuaternionAlgebra.imJ heq
  have h3 := congrArg QuaternionAlgebra.imK heq
  simp only [toQuaternion, numerator, ZPhi.toReal_add', ZPhi.toReal_sub', ZPhi.toReal_mul',
    ZPhi.toReal_phi, ZPhi.toReal_one, ZPhi.toReal_ofInt, Int.cast_ofNat] at h0 h1 h2 h3
  have hc : c = g := ZPhi.toReal_injective (by linarith [h2])
  subst g
  have hd : d = h := ZPhi.toReal_injective (by linarith [h3])
  subst h
  apply congrArg Icosian.mk
  apply phi4_ext
  all_goals apply ZPhi.toReal_injective
  all_goals simp only
  all_goals linarith [h0, h1]

/-- The reduced norm agrees with the squared ambient quaternion length. -/
theorem numerator_norm (x : Icosian) :
    Phi4.dot (numerator x) (numerator x) = ZPhi.ofInt 4 * norm x := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  apply ZPhi.toReal_injective
  simp only [Phi4.dot, numerator, norm, ZPhi.toReal_add', ZPhi.toReal_sub',
    ZPhi.toReal_mul', ZPhi.toReal_phi, ZPhi.toReal_one, ZPhi.toReal_ofInt, Int.cast_ofNat]
  ring_nf
  simp only [ZPhi.golden_sq]
  ring

@[expose] noncomputable def physicalNormSq (x : Icosian) : ℝ :=
  ZPhi.toReal (Phi4.dot (numerator x) (numerator x)) / 4

theorem physicalNormSq_eq (x : Icosian) : physicalNormSq x = ZPhi.toReal (norm x) := by
  rw [physicalNormSq, numerator_norm, ZPhi.toReal_mul', ZPhi.toReal_ofInt]
  norm_num

theorem quaternion_normSq (x : Icosian) :
    Quaternion.normSq (toQuaternion x) = physicalNormSq x := by
  simp only [Quaternion.normSq_def', toQuaternion, physicalNormSq, Phi4.dot,
    ZPhi.toReal_add', ZPhi.toReal_mul']
  ring

theorem mul_assoc (x y z : Icosian) : mul (mul x y) z = mul x (mul y z) := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  rcases y with ⟨⟨e, f, g, h⟩⟩
  rcases z with ⟨⟨i, j, k, l⟩⟩
  apply congrArg Icosian.mk
  apply phi4_ext
  all_goals apply ZPhi.toReal_injective
  all_goals simp only [mul, ZPhi.toReal_add', ZPhi.toReal_sub', ZPhi.toReal_mul',
    ZPhi.toReal_phi, ZPhi.toReal_one, ZPhi.toReal_ofInt, Int.cast_ofNat]
  all_goals ring_nf
  all_goals simp only [ZPhi.golden_sq]
  all_goals ring

theorem one_mul (x : Icosian) : mul one x = x := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  apply congrArg Icosian.mk
  apply phi4_ext
  all_goals apply ZPhi.toReal_injective
  all_goals simp only [one, ZPhi.toReal_add', ZPhi.toReal_sub', ZPhi.toReal_mul',
    ZPhi.toReal_phi, ZPhi.toReal_one, ZPhi.toReal_zero', ZPhi.toReal_ofInt, Int.cast_ofNat]
  all_goals ring

theorem mul_one (x : Icosian) : mul x one = x := by
  rcases x with ⟨⟨a, b, c, d⟩⟩
  apply congrArg Icosian.mk
  apply phi4_ext
  all_goals apply ZPhi.toReal_injective
  all_goals simp only [one, ZPhi.toReal_add', ZPhi.toReal_sub', ZPhi.toReal_mul',
    ZPhi.toReal_phi, ZPhi.toReal_one, ZPhi.toReal_zero', ZPhi.toReal_ofInt, Int.cast_ofNat]
  all_goals ring

/-- Integral inverse to `ofE8`, in the existing E8 simple-root coordinates. -/
@[expose] def toE8 (x : Icosian) : E8.IntVector :=
  let a := x.coeff.c0
  let b := x.coeff.c1
  let c := x.coeff.c2
  let d := x.coeff.c3
  ![d.b, b.b+c.b+2*d.b, a.a+c.a+d.a+b.b+c.b+2*d.b,
    c.a+d.a+2*b.b+2*c.b+4*d.b, b.a+c.a+d.a+2*b.b+2*c.b+4*d.b,
    d.a+2*b.b+2*c.b+3*d.b, a.b+b.b+2*c.b+2*d.b, c.b+d.b]

theorem toE8_ofE8 (n : E8.IntVector) : toE8 (ofE8 n) = n := by
  ext i
  fin_cases i <;> norm_num [toE8, ofE8] <;> omega

theorem ofE8_toE8 (x : Icosian) : ofE8 (toE8 x) = x := by
  rcases x with ⟨⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩⟩
  norm_num [ofE8, toE8]
  omega

/-- The icosian simple basis has exactly the existing E8 Gram matrix. -/
theorem simple_gram :
    ∀ i j : E8.Index,
      (Phi4.dot (numerator (simple i)) (numerator (simple j))).a = 2 * E8.gram i j := by
  decide +kernel

/-- The E8 quadratic form is the weighted physical/internal scalar product. -/
@[expose] noncomputable def weightedInner (x y : Icosian) : ℝ :=
  let d := Phi4.dot (numerator x) (numerator y)
  ((1 - 1 / √5) * ZPhi.toReal d + (1 + 1 / √5) * ZPhi.toConjugateReal d) / 4

theorem weightedInner_eq (x y : Icosian) :
    weightedInner x y = (((Phi4.dot (numerator x) (numerator y)).a : ℤ) : ℝ) / 2 := by
  have h := ZPhi.weighted_trace (Phi4.dot (numerator x) (numerator y))
  simp only [weightedInner]
  linarith

theorem simple_weighted_gram (i j : E8.Index) :
    weightedInner (simple i) (simple j) = (E8.gram i j : ℝ) := by
  rw [weightedInner_eq, simple_gram]
  push_cast
  ring

theorem weightedInner_ofE8 (n m : E8.IntVector) :
    weightedInner (ofE8 n) (ofE8 m) = ((n ⬝ᵥ E8.gram *ᵥ m : ℤ) : ℝ) := by
  rw [weightedInner_eq]
  have h : (Phi4.dot (numerator (ofE8 n)) (numerator (ofE8 m))).a =
      2 * (n ⬝ᵥ E8.gram *ᵥ m) := by
    norm_num [ofE8, numerator, Phi4.dot, ZPhi.ofInt, ZPhi.one, ZPhi.phi,
      ZPhi.add, ZPhi.sub, ZPhi.neg, ZPhi.mul, dotProduct, mulVec,
      E8.gram, Fin.sum_univ_succ]
    simp only [ZPhi.add_a, ZPhi.add_b, ZPhi.sub_a, ZPhi.sub_b, ZPhi.mul_a, ZPhi.mul_b]
    ring
  rw [h]
  push_cast
  ring

theorem lattice_isometry (n m : E8.IntVector) :
    weightedInner (ofE8 n) (ofE8 m) = E8.place n ⬝ᵥ E8.place m := by
  rw [weightedInner_ofE8, E8.place_dot]

/-- The two scaled coordinate blocks form an orthogonal Euclidean embedding. -/
@[expose] noncomputable def orthogonalEmbedding (x : Icosian) : E8.Index → ℝ :=
  let q := numerator x
  let p := √(1 - 1 / √5)
  let s := √(1 + 1 / √5)
  ![p * ZPhi.toReal q.c0 / 2, p * ZPhi.toReal q.c1 / 2,
    p * ZPhi.toReal q.c2 / 2, p * ZPhi.toReal q.c3 / 2,
    s * ZPhi.toConjugateReal q.c0 / 2, s * ZPhi.toConjugateReal q.c1 / 2,
    s * ZPhi.toConjugateReal q.c2 / 2, s * ZPhi.toConjugateReal q.c3 / 2]

/-- The first coordinate block is the Euclidean orthogonal physical projection. -/
@[expose] noncomputable def orthogonalPhysical (x : Icosian) : Fin 4 → ℝ :=
  ![orthogonalEmbedding x 0, orthogonalEmbedding x 1,
    orthogonalEmbedding x 2, orthogonalEmbedding x 3]

theorem physical_weight_nonneg : 0 ≤ (1 - 1 / √5 : ℝ) := by
  have hs : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) < √5 := by positivity
  have h : (1 : ℝ) ≤ √5 := by nlinarith
  exact sub_nonneg.mpr ((div_le_one hp).mpr h)

theorem internal_weight_nonneg : 0 ≤ (1 + 1 / √5 : ℝ) := by positivity

theorem orthogonalEmbedding_dot (x y : Icosian) :
    orthogonalEmbedding x ⬝ᵥ orthogonalEmbedding y = weightedInner x y := by
  have hp := Real.sq_sqrt physical_weight_nonneg
  have hs := Real.sq_sqrt internal_weight_nonneg
  simp only [one_div] at hp hs
  norm_num [orthogonalEmbedding, weightedInner, dotProduct, Fin.sum_univ_succ,
    Phi4.dot, ZPhi.toReal_add', ZPhi.toReal_mul',
    ZPhi.toConjugateReal_add', ZPhi.toConjugateReal_mul']
  ring_nf
  rw [hp, hs]
  ring

theorem orthogonalPhysical_normSq (x : Icosian) :
    orthogonalPhysical x ⬝ᵥ orthogonalPhysical x =
      (1 - 1 / √5) * physicalNormSq x := by
  have hp := Real.sq_sqrt physical_weight_nonneg
  simp only [one_div] at hp
  norm_num [orthogonalPhysical, orthogonalEmbedding, physicalNormSq, dotProduct,
    Fin.sum_univ_succ, Phi4.dot, ZPhi.toReal_add', ZPhi.toReal_mul']
  ring_nf
  rw [hp]
  ring

theorem root_coefficients_reconstruct :
    ∀ r ∈ E8.roots, List.ofFn (E8.basis *ᵥ rootCoefficients r) = r := by
  decide +kernel

theorem rootCoefficients_basis (n : E8.IntVector) :
    rootCoefficients (List.ofFn (E8.basis *ᵥ n)) = n := by
  ext i
  fin_cases i <;>
    norm_num [rootCoefficients, E8.basis, E8.simpleRoots, mulVec, dotProduct,
      Fin.sum_univ_succ] <;> omega

end TessellaExact.Icosian
