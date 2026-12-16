module

public import Tessella.Proofs.Tilings.Penrose.ExactBridge.ComplexP2
public import Tessella.Exact.Algebra.Zeta10
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Exact {lit}`ℤ[ζ₁₀]` interpretation

The executable coefficient ring is connected to the Complex P2 model through
one injective ring homomorphism {lit}`toComplexHom : Zeta10 →+* ℂ`. The {name}`CommRing`
structure is pulled back along {lit}`toComplex_injective`, avoiding manual axiom
boilerplate.
-/

public section

namespace Tessella.Exact.Zeta10

open Tessella.Proofs.P2

@[ext] theorem ext {x y : Zeta10} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x
  cases y
  simp_all

instance : Zero Zeta10 := ⟨zero⟩
instance : One Zeta10 := ⟨one⟩
instance : SMul ℕ Zeta10 := ⟨nsmul⟩
instance : SMul ℤ Zeta10 := ⟨zsmul⟩
instance : NatCast Zeta10 := ⟨fun n => ofInt (Int.ofNat n)⟩
instance : IntCast Zeta10 := ⟨ofInt⟩

/-- Evaluate normal-form coefficients in the Complex primitive root. -/
@[expose] noncomputable def toComplex (x : Zeta10) : ℂ :=
  (x.c0 : ℂ) + (x.c1 : ℂ) * ζ + (x.c2 : ℂ) * ζ ^ 2 +
    (x.c3 : ℂ) * ζ ^ 3

/-- The interpretation sends exact zero to Complex zero. -/
@[simp] theorem toComplex_zero : toComplex zero = 0 := by
  simp [toComplex, zero]

/-- The interpretation sends exact one to Complex one. -/
@[simp] theorem toComplex_one : toComplex one = 1 := by
  simp [toComplex, one]

/-- The interpretation preserves normal-form addition. -/
@[simp] theorem toComplex_add (x y : Zeta10) :
    toComplex (add x y) = toComplex x + toComplex y := by
  cases x
  cases y
  simp [toComplex, add]
  ring

/-- The interpretation preserves normal-form subtraction. -/
@[simp] theorem toComplex_sub (x y : Zeta10) :
    toComplex (sub x y) = toComplex x - toComplex y := by
  cases x
  cases y
  simp [toComplex, sub]
  ring

/-- The interpretation preserves normal-form negation. -/
@[simp] theorem toComplex_neg (x : Zeta10) :
    toComplex (neg x) = -toComplex x := by
  cases x
  simp [toComplex, neg]
  ring

/-- The interpretation preserves integer scaling. -/
@[simp] theorem toComplex_scale (x : Zeta10) (k : Int) :
    toComplex (scale x k) = (k : ℂ) * toComplex x := by
  cases x
  simp [toComplex, scale]
  ring

/-- The interpretation preserves the reduced cyclotomic multiplication. -/
@[simp] theorem toComplex_mul (x y : Zeta10) :
    toComplex (mul x y) = toComplex x * toComplex y := by
  cases x with
  | mk x0 x1 x2 x3 =>
    cases y with
    | mk y0 y1 y2 y3 =>
      have h4' : ζ ^ 4 = ζ ^ 3 - ζ ^ 2 + ζ - 1 := by
        linear_combination zeta_cyclotomic_relation
      have h5 := zeta_pow_five
      have h6' : ζ ^ 6 = -ζ := by
        rw [pow_succ, h5]; ring
      simp only [toComplex, mul]
      push_cast
      ring_nf
      rw [h4', h5, h6']
      ring

/-- The interpretation preserves executable natural powers. -/
@[simp] theorem toComplex_pow (x : Zeta10) (n : Nat) :
    toComplex (pow x n) = toComplex x ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, ih, pow_succ]

/-- The distinguished coefficient is interpreted as the Complex root. -/
@[simp] theorem toComplex_zeta : toComplex zeta = ζ := by
  simp [toComplex, zeta]

/-- Interpret integer coefficients as scalar Complex numbers. -/
@[simp] theorem toComplex_ofInt (n : Int) : toComplex (ofInt n) = (n : ℂ) := by
  simp [toComplex, ofInt]

/-- Polynomial coefficient encoding of the executable normal form. -/
private noncomputable def toPolynomial (x : Zeta10) : Polynomial ℚ :=
  Polynomial.C (x.c0 : ℚ) + Polynomial.C (x.c1 : ℚ) * Polynomial.X +
    Polynomial.C (x.c2 : ℚ) * Polynomial.X ^ 2 +
    Polynomial.C (x.c3 : ℚ) * Polynomial.X ^ 3

private theorem aeval_toPolynomial (x : Zeta10) :
    (Polynomial.aeval ζ) (toPolynomial x) = toComplex x := by
  simp [toPolynomial, toComplex]

private theorem natDegree_toPolynomial_le (x : Zeta10) :
    (toPolynomial x).natDegree ≤ 3 := by
  unfold toPolynomial
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    · exact le_trans Polynomial.natDegree_mul_le (by simp)
  · exact le_trans Polynomial.natDegree_mul_le (by simp)

private theorem toPolynomial_ne_zero (x : Zeta10) (hx : x ≠ zero) :
    toPolynomial x ≠ 0 := by
  intro hp
  apply hx
  ext
  · have h := congrArg (fun p => p.coeff 0) hp
    simp only [toPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    norm_num at h
    exact h
  · have h := congrArg (fun p => p.coeff 1) hp
    simp only [toPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    norm_num at h
    exact h
  · have h := congrArg (fun p => p.coeff 2) hp
    simp only [toPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    norm_num at h
    exact h
  · have h := congrArg (fun p => p.coeff 3) hp
    simp only [toPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    norm_num at h
    exact h

/-- The canonical four-coefficient interpretation is injective in {lean}`ℂ`. -/
theorem toComplex_injective : Function.Injective toComplex := by
  intro x y hxy
  by_contra hne
  let d : Zeta10 := sub x y
  have hd : d ≠ zero := by
    intro hz
    apply hne
    have h0 := congrArg Zeta10.c0 hz
    have h1 := congrArg Zeta10.c1 hz
    have h2 := congrArg Zeta10.c2 hz
    have h3 := congrArg Zeta10.c3 hz
    simp only [d, sub, zero] at h0 h1 h2 h3
    ext <;> omega
  have heval : (Polynomial.aeval ζ) (toPolynomial d) = 0 := by
    rw [aeval_toPolynomial]
    simp [d, hxy]
  have hdegree := minpoly.degree_le_of_ne_zero ℚ ζ
    (toPolynomial_ne_zero d hd) heval
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic 10 ℚ :=
    (Polynomial.cyclotomic_eq_minpoly_rat zeta_isPrimitiveRoot (by norm_num)).symm
  rw [hmin, Polynomial.degree_cyclotomic] at hdegree
  have hpdegree := Polynomial.degree_le_natDegree (p := toPolynomial d)
  have hbound := natDegree_toPolynomial_le d
  have : (4 : WithBot ℕ) ≤ 3 :=
    le_trans hdegree (le_trans hpdegree (WithBot.coe_le_coe.mpr hbound))
  norm_num at this

/-- Verified ring structure for the executable normal forms, pulled back along
{name}`toComplex_injective`. -/
noncomputable instance : CommRing Zeta10 :=
  toComplex_injective.commRing toComplex
    toComplex_zero
    toComplex_one
    toComplex_add
    toComplex_mul
    toComplex_neg
    toComplex_sub
    (fun n x => by
      change toComplex (nsmul n x) = n • toComplex x
      simp [nsmul])
    (fun n x => by
      change toComplex (zsmul n x) = n • toComplex x
      simp [zsmul])
    toComplex_pow
    (fun n => by
      change toComplex (ofInt (Int.ofNat n)) = (n : ℂ)
      simp)
    toComplex_ofInt

/-- The single ring homomorphism used for exact-generator transfer. -/
@[expose] noncomputable def toComplexHom : Zeta10 →+* ℂ where
  toFun := toComplex
  map_zero' := toComplex_zero
  map_one' := toComplex_one
  map_add' := toComplex_add
  map_mul' := toComplex_mul

/-- The canonical four-coefficient ring homomorphism is injective in {lean}`ℂ`. -/
theorem toComplexHom_injective : Function.Injective toComplexHom :=
  toComplex_injective

@[simp] theorem toComplexHom_zero : toComplexHom zero = 0 := toComplex_zero
@[simp] theorem toComplexHom_one : toComplexHom one = 1 := toComplex_one
@[simp] theorem toComplexHom_zeta : toComplexHom zeta = ζ := toComplex_zeta
@[simp] theorem toComplexHom_ofInt (n : Int) : toComplexHom (ofInt n) = (n : ℂ) :=
  toComplex_ofInt n
@[simp] theorem toComplexHom_scale (x : Zeta10) (k : Int) :
    toComplexHom (scale x k) = (k : ℂ) * toComplexHom x := toComplex_scale x k
@[simp] theorem toComplexHom_pow (x : Zeta10) (n : Nat) :
    toComplexHom (x ^ n) = toComplexHom x ^ n := toComplexHom.map_pow x n
@[simp] theorem toComplexHom_powRaw (x : Zeta10) (n : Nat) :
    toComplexHom (pow x n) = toComplexHom x ^ n := toComplex_pow x n
@[simp] theorem toComplexHom_mulRaw (x y : Zeta10) :
    toComplexHom (mul x y) = toComplexHom x * toComplexHom y := toComplex_mul x y
@[simp] theorem toComplexHom_rotateStep (x : Zeta10) :
    toComplexHom (rotateStep x) = ζ * toComplexHom x := by
  rw [rotateStep_eq_mul, toComplexHom_mulRaw, toComplexHom_zeta]
@[simp] theorem toComplexHom_rotate (k : Nat) (x : Zeta10) :
    toComplexHom (rotate k x) = ζ ^ k * toComplexHom x := by
  induction k with
  | zero => simp [rotate]
  | succ k ih =>
      simp only [rotate, toComplexHom_rotateStep, ih, pow_succ]
      ring

end Tessella.Exact.Zeta10
