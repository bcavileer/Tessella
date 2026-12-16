module

public import Tessella.Exact.Algebra.Zeta8
public import Tessella.Proofs.Core.Geometry.Plane
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex interpretation of {lit}`ℤ[ζ₈]` and Ammann–Beenker dual tile geometry

Connects {name}`Tessella.Exact.Zeta8` to {lean}`ℂ` via the primitive eighth root {lit}`ζ₈`,
derives {lit}`CommRing Zeta8` via `toComplex_injective.commRing`, and proves that
every Ammann–Beenker dual tile {lit}`[base, base + ζ₈^k, base + ζ₈^k + ζ₈^l, base + ζ₈^l]`
(`k < l < 4`) has four unit edges and strictly positive signed area (unit square
for {lit}`l - k = 2`, 45° rhombus for {lit}`l - k ∈ {1, 3}`).
-/

public section

namespace Tessella.Exact.Zeta8

open Complex

/-- The primitive eighth root `exp(2πi / 8) = exp(iπ / 4)`. -/
@[expose] noncomputable def ζ₈ : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 8)

theorem zeta8_isPrimitiveRoot : IsPrimitiveRoot ζ₈ 8 := by
  simpa [ζ₈] using Complex.isPrimitiveRoot_exp 8 (by norm_num)

theorem zeta8_pow_four : ζ₈ ^ 4 = -1 := by
  have h : ζ₈ ^ 4 = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    rw [ζ₈, ← Complex.exp_natCast_mul]
    congr 1
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

theorem normSq_zeta8 : Complex.normSq ζ₈ = 1 := by
  have h : ζ₈ = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [ζ₈]; congr 1; push_cast; ring
  rw [h, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem normSq_zeta8_pow (n : Nat) : Complex.normSq (ζ₈ ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Complex.normSq_mul, ih, normSq_zeta8, one_mul]

@[ext] theorem ext {x y : Zeta8} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp_all

instance : Zero Zeta8 := ⟨zero⟩
instance : One Zeta8 := ⟨one⟩
instance : SMul ℕ Zeta8 := ⟨nsmul⟩
instance : SMul ℤ Zeta8 := ⟨zsmul⟩
instance : NatCast Zeta8 := ⟨fun n => ofInt (Int.ofNat n)⟩
instance : IntCast Zeta8 := ⟨ofInt⟩

@[expose] noncomputable def toComplex (x : Zeta8) : ℂ :=
  (x.c0 : ℂ) + (x.c1 : ℂ) * ζ₈ + (x.c2 : ℂ) * ζ₈ ^ 2 +
    (x.c3 : ℂ) * ζ₈ ^ 3

@[simp] theorem toComplex_zero : toComplex zero = 0 := by simp [toComplex, zero]
@[simp] theorem toComplex_one : toComplex one = 1 := by simp [toComplex, one]
@[simp] theorem toComplex_zeta : toComplex zeta = ζ₈ := by simp [toComplex, zeta]
@[simp] theorem toComplex_ofInt (n : Int) : toComplex (ofInt n) = (n : ℂ) := by
  simp [toComplex, ofInt]

@[simp] theorem toComplex_add (x y : Zeta8) :
    toComplex (add x y) = toComplex x + toComplex y := by
  cases x; cases y; simp [toComplex, add]; ring

@[simp] theorem toComplex_sub (x y : Zeta8) :
    toComplex (sub x y) = toComplex x - toComplex y := by
  cases x; cases y; simp [toComplex, sub]; ring

@[simp] theorem toComplex_neg (x : Zeta8) :
    toComplex (neg x) = -toComplex x := by
  cases x; simp [toComplex, neg]; ring

@[simp] theorem toComplex_scale (x : Zeta8) (k : Int) :
    toComplex (scale x k) = (k : ℂ) * toComplex x := by
  cases x; simp [toComplex, scale]; ring

@[simp] theorem toComplex_mul (x y : Zeta8) :
    toComplex (mul x y) = toComplex x * toComplex y := by
  have h4 := zeta8_pow_four
  have h5 : ζ₈ ^ 5 = -ζ₈ := by rw [pow_succ, h4]; ring
  have h6 : ζ₈ ^ 6 = -ζ₈ ^ 2 := by rw [pow_succ, h5]; ring
  cases x; cases y
  simp only [toComplex, mul]
  push_cast
  ring_nf
  rw [h4, h5, h6]
  ring

@[simp] theorem toComplex_pow (x : Zeta8) (n : Nat) :
    toComplex (pow x n) = toComplex x ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, ih, pow_succ]

private noncomputable def toPolynomial (x : Zeta8) : Polynomial ℚ :=
  Polynomial.C (x.c0 : ℚ) + Polynomial.C (x.c1 : ℚ) * Polynomial.X +
    Polynomial.C (x.c2 : ℚ) * Polynomial.X ^ 2 +
    Polynomial.C (x.c3 : ℚ) * Polynomial.X ^ 3

private theorem aeval_toPolynomial (x : Zeta8) :
    (Polynomial.aeval ζ₈) (toPolynomial x) = toComplex x := by
  simp [toPolynomial, toComplex]

private theorem natDegree_toPolynomial_le (x : Zeta8) :
    (toPolynomial x).natDegree ≤ 3 := by
  unfold toPolynomial
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    · exact le_trans Polynomial.natDegree_mul_le (by simp)
  · exact le_trans Polynomial.natDegree_mul_le (by simp)

private theorem toPolynomial_ne_zero (x : Zeta8) (hx : x ≠ zero) :
    toPolynomial x ≠ 0 := by
  intro hp
  apply hx
  ext
  · have h := congrArg (fun p => p.coeff 0) hp
    simp only [toPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    norm_num at h; exact h
  · have h := congrArg (fun p => p.coeff 1) hp
    simp only [toPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    norm_num at h; exact h
  · have h := congrArg (fun p => p.coeff 2) hp
    simp only [toPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    norm_num at h; exact h
  · have h := congrArg (fun p => p.coeff 3) hp
    simp only [toPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    norm_num at h; exact h

theorem toComplex_injective : Function.Injective toComplex := by
  intro x y hxy
  by_contra hne
  let d : Zeta8 := sub x y
  have hd : d ≠ zero := by
    intro hz
    apply hne
    have h0 := congrArg Zeta8.c0 hz
    have h1 := congrArg Zeta8.c1 hz
    have h2 := congrArg Zeta8.c2 hz
    have h3 := congrArg Zeta8.c3 hz
    simp only [d, sub, zero] at h0 h1 h2 h3
    ext <;> omega
  have heval : (Polynomial.aeval ζ₈) (toPolynomial d) = 0 := by
    rw [aeval_toPolynomial]; simp [d, hxy]
  have hdegree := minpoly.degree_le_of_ne_zero ℚ ζ₈ (toPolynomial_ne_zero d hd) heval
  have hmin : minpoly ℚ ζ₈ = Polynomial.cyclotomic 8 ℚ :=
    (Polynomial.cyclotomic_eq_minpoly_rat zeta8_isPrimitiveRoot (by norm_num)).symm
  rw [hmin, Polynomial.degree_cyclotomic] at hdegree
  have hpdegree := Polynomial.degree_le_natDegree (p := toPolynomial d)
  have hbound := natDegree_toPolynomial_le d
  have : (4 : WithBot ℕ) ≤ 3 :=
    le_trans hdegree (le_trans hpdegree (WithBot.coe_le_coe.mpr hbound))
  norm_num at this

noncomputable instance : CommRing Zeta8 :=
  toComplex_injective.commRing toComplex
    toComplex_zero toComplex_one toComplex_add toComplex_mul toComplex_neg toComplex_sub
    (fun n x => by change toComplex (nsmul n x) = n • toComplex x; simp [nsmul])
    (fun n x => by change toComplex (zsmul n x) = n • toComplex x; simp [zsmul])
    toComplex_pow
    (fun n => by change toComplex (ofInt (Int.ofNat n)) = (n : ℂ); simp)
    toComplex_ofInt

@[expose] noncomputable def toComplexHom : Zeta8 →+* ℂ where
  toFun := toComplex
  map_zero' := toComplex_zero
  map_one' := toComplex_one
  map_add' := toComplex_add
  map_mul' := toComplex_mul

theorem toComplexHom_injective : Function.Injective toComplexHom :=
  toComplex_injective

private theorem zeta8_pow_eq_exp (n : Nat) :
    ζ₈ ^ n = Complex.exp ((((n : ℝ) * (Real.pi / 4)) : ℝ) * Complex.I) := by
  rw [ζ₈, ← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

/-- Every Ammann–Beenker dual tile for grid directions `k < l < 4` has four
unit-length edges and strictly positive signed area {lit}`sin((l - k) * π / 4)`. -/
theorem ammannTile_unit_edges_and_pos_area (base : Zeta8) (k l : Nat)
    (hkl : k < l) (hl : l < 4) :
    let v0 := toComplexHom base
    let v1 := toComplexHom (base + pow zeta k)
    let v2 := toComplexHom (base + pow zeta k + pow zeta l)
    let v3 := toComplexHom (base + pow zeta l)
    Complex.normSq (v1 - v0) = 1 ∧
    Complex.normSq (v2 - v1) = 1 ∧
    Complex.normSq (v3 - v2) = 1 ∧
    Complex.normSq (v0 - v3) = 1 ∧
    0 < Tessella.Proofs.signedArea v0 v1 v3 := by
  have hk : toComplexHom (pow zeta k) = ζ₈ ^ k := by
    change toComplex (pow zeta k) = _; simp
  have hl' : toComplexHom (pow zeta l) = ζ₈ ^ l := by
    change toComplex (pow zeta l) = _; simp
  dsimp only
  simp only [map_add, hk, hl']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using normSq_zeta8_pow k
  · simpa using normSq_zeta8_pow l
  · rw [show toComplexHom base + ζ₈ ^ l - (toComplexHom base + ζ₈ ^ k + ζ₈ ^ l) = -(ζ₈ ^ k) by ring,
      Complex.normSq_neg]
    exact normSq_zeta8_pow k
  · rw [show toComplexHom base - (toComplexHom base + ζ₈ ^ l) = -(ζ₈ ^ l) by ring,
      Complex.normSq_neg]
    exact normSq_zeta8_pow l
  · rw [show toComplexHom base + ζ₈ ^ k = toComplexHom base + ζ₈ ^ k from rfl]
    have hshift := Tessella.Proofs.signedArea_add (toComplexHom base) 0 (ζ₈ ^ k) (ζ₈ ^ l)
    simp only [add_zero] at hshift
    rw [hshift, Tessella.Proofs.signedArea, zeta8_pow_eq_exp k, zeta8_pow_eq_exp l]
    simp only [Complex.zero_re, Complex.zero_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hsin : Real.cos ((k : ℝ) * (Real.pi / 4)) * Real.sin ((l : ℝ) * (Real.pi / 4)) -
        Real.sin ((k : ℝ) * (Real.pi / 4)) * Real.cos ((l : ℝ) * (Real.pi / 4)) =
        Real.sin (((l : ℝ) - (k : ℝ)) * (Real.pi / 4)) := by
      rw [show ((l : ℝ) - (k : ℝ)) * (Real.pi / 4) =
        (l : ℝ) * (Real.pi / 4) - (k : ℝ) * (Real.pi / 4) by ring, Real.sin_sub]
      ring
    rw [hsin]
    apply Real.sin_pos_of_pos_of_lt_pi
    · have h1 : (1 : ℝ) ≤ (l : ℝ) - (k : ℝ) := by
        have : k + 1 ≤ l := hkl
        have : ((k + 1 : Nat) : ℝ) ≤ (l : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      nlinarith [Real.pi_pos]
    · have h3 : (l : ℝ) - (k : ℝ) ≤ 3 := by
        have : l ≤ 3 := by omega
        have : (l : ℝ) ≤ 3 := by exact_mod_cast this
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      nlinarith [Real.pi_pos]

end Tessella.Exact.Zeta8
