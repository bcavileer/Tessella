module

public import TessellaComplex.P2
public import TessellaExact.Zeta10

/-!
# Exact `ℤ[ζ₁₀]` interpretation

The executable coefficient ring is connected to the Complex P2 model through
one ring homomorphism. Exact generator proofs should commute through this map
and avoid duplicating theorem bridges.
-/

@[expose] public section

namespace TessellaExact.Zeta10

open TessellaComplex.P2

theorem ext {x y : Zeta10} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x
  cases y
  simp_all

instance : Zero Zeta10 := ⟨zero⟩
instance : One Zeta10 := ⟨one⟩
instance : NSMul Zeta10 := ⟨nsmul⟩
instance : ZSMul Zeta10 := ⟨zsmul⟩
instance : NPow Zeta10 := ⟨fun n x => pow x n⟩
instance : NatCast Zeta10 := ⟨fun n => ofInt (Int.ofNat n)⟩
instance : IntCast Zeta10 := ⟨ofInt⟩

/-- Verified ring structure for the executable normal forms. -/
instance : CommRing Zeta10 where
  zero := zero
  add := add
  zero_add x := by
    change add zero x = x
    cases x
    apply ext <;> simp [add, zero]
  add_zero x := by
    change add x zero = x
    cases x
    apply ext <;> simp [add, zero]
  add_assoc x y z := by
    change add (add x y) z = add x (add y z)
    cases x; cases y; cases z
    apply ext <;> simp [add] <;> ring
  nsmul := nsmul
  nsmul_zero x := by
    change nsmul 0 x = zero
    cases x
    apply ext <;> simp [nsmul, scale, zero]
  nsmul_succ n x := by
    change nsmul (n + 1) x = add (nsmul n x) x
    cases x
    apply ext <;> simp [nsmul, scale, add]
    all_goals ring
  add_comm x y := by
    change add x y = add y x
    cases x; cases y
    apply ext <;> simp [add] <;> ring
  one := one
  mul := mul
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    cases x; cases y; cases z
    apply ext <;> simp [mul] <;> ring
  one_mul x := by
    change mul one x = x
    cases x
    apply ext <;> simp [one, mul]
  mul_one x := by
    change mul x one = x
    cases x
    apply ext <;> simp [one, mul]
  npow := fun n x => pow x n
  npow_zero x := by rfl
  npow_succ n x := by rfl
  zero_mul x := by
    change mul zero x = zero
    cases x
    apply ext <;> simp [zero, mul]
  mul_zero x := by
    change mul x zero = zero
    cases x
    apply ext <;> simp [zero, mul]
  left_distrib x y z := by
    change mul x (add y z) = add (mul x y) (mul x z)
    cases x; cases y; cases z
    apply ext <;> simp [mul, add] <;> ring
  right_distrib x y z := by
    change mul (add x y) z = add (mul x z) (mul y z)
    cases x; cases y; cases z
    apply ext <;> simp [mul, add] <;> ring
  natCast := fun n => ofInt (Int.ofNat n)
  natCast_zero := by rfl
  natCast_succ n := by
    change ofInt (Int.ofNat (n + 1)) = add (ofInt (Int.ofNat n)) one
    apply ext <;> simp [ofInt, one, add]
  neg := neg
  sub := sub
  zsmul := zsmul
  sub_eq_add_neg x y := by
    change sub x y = add x (neg y)
    cases x; cases y
    apply ext <;> simp [sub, add, neg] <;> ring
  zsmul_zero' x := by
    change zsmul 0 x = zero
    cases x
    apply ext <;> simp [zsmul, scale, zero]
  zsmul_succ' n x := by
    change zsmul (Int.ofNat (n + 1)) x = add (zsmul (Int.ofNat n) x) x
    cases x
    apply ext <;> simp [zsmul, scale, add]
    all_goals ring
  zsmul_neg' n x := by
    change zsmul (Int.negSucc n) x = neg (zsmul (Int.ofNat (n + 1)) x)
    have hn : Int.negSucc n = -Int.ofNat (n + 1) :=
      Int.cast_negSucc (R := Int) n
    cases x
    apply ext <;> simp [zsmul, scale, neg, hn] <;> ring
  neg_add_cancel x := by
    change add (neg x) x = zero
    cases x
    apply ext <;> simp [neg, add, zero]
  intCast := ofInt
  intCast_ofNat n := by rfl
  intCast_negSucc n := by
    change ofInt (Int.negSucc n) = neg (ofInt (Int.ofNat (n + 1)))
    have hn : Int.negSucc n = -Int.ofNat (n + 1) :=
      Int.cast_negSucc (R := Int) n
    apply ext <;> simp [ofInt, neg, hn]
  mul_comm x y := by
    change mul x y = mul y x
    cases x; cases y
    apply ext <;> simp [mul] <;> ring

/-- Evaluate normal-form coefficients in the Complex primitive root. -/
noncomputable def toComplex (x : Zeta10) : ℂ :=
  (x.c0 : ℂ) + (x.c1 : ℂ) * ζ + (x.c2 : ℂ) * ζ ^ 2 +
    (x.c3 : ℂ) * ζ ^ 3

/-- The interpretation sends exact zero to Complex zero. -/
theorem toComplex_zero : toComplex zero = 0 := by
  simp [toComplex, zero]

/-- The interpretation sends exact one to Complex one. -/
theorem toComplex_one : toComplex one = 1 := by
  simp [toComplex, one]

/-- The interpretation preserves normal-form addition. -/
theorem toComplex_add (x y : Zeta10) :
    toComplex (add x y) = toComplex x + toComplex y := by
  cases x
  cases y
  simp [toComplex, add]
  ring

/-- The interpretation preserves normal-form negation. -/
theorem toComplex_neg (x : Zeta10) :
    toComplex (neg x) = -toComplex x := by
  cases x
  simp [toComplex, neg]
  ring

/-- The interpretation preserves the reduced cyclotomic multiplication. -/
theorem toComplex_mul (x y : Zeta10) :
    toComplex (mul x y) = toComplex x * toComplex y := by
  cases x with
  | mk x0 x1 x2 x3 =>
    cases y with
    | mk y0 y1 y2 y3 =>
      have h4 := zeta_cyclotomic_relation
      have h5 := zeta_pow_five
      have h6 : ζ ^ 6 + ζ = 0 := by
        rw [pow_succ, zeta_pow_five]
        ring
      have h4' : ζ ^ 4 = ζ ^ 3 - ζ ^ 2 + ζ - 1 := by
        linear_combination h4
      have h6' : ζ ^ 6 = -ζ := by
        linear_combination h6
      simp only [toComplex, mul]
      push_cast
      ring_nf
      rw [h4', h5, h6']
      ring

/-- The distinguished coefficient is interpreted as the Complex root. -/
theorem toComplex_zeta : toComplex zeta = ζ := by
  simp [toComplex, zeta]

/-- The single ring homomorphism used for exact-generator transfer. -/
noncomputable def toComplexHom : Zeta10 →+* ℂ where
  toFun := toComplex
  map_zero' := toComplex_zero
  map_one' := toComplex_one
  map_add' := toComplex_add
  map_mul' := toComplex_mul

/-- The homomorphism sends the executable zero to zero. -/
theorem toComplexHom_zero : toComplexHom zero = 0 := by
  simpa [toComplexHom] using toComplex_zero

/-- The homomorphism sends the executable one to one. -/
theorem toComplexHom_one : toComplexHom one = 1 := by
  simpa [toComplexHom] using toComplex_one

/-- The homomorphism sends the coefficient generator to `ζ`. -/
theorem toComplexHom_zeta : toComplexHom zeta = ζ := by
  simpa [toComplexHom] using toComplex_zeta

/-- Interpret executable natural powers. -/
theorem toComplexHom_pow (x : Zeta10) (n : Nat) :
    toComplexHom (x ^ n) = toComplexHom x ^ n :=
  toComplexHom.map_pow x n

/-- Interpret the raw executable natural-power function. -/
theorem toComplexHom_powRaw (x : Zeta10) (n : Nat) :
    toComplexHom (pow x n) = toComplexHom x ^ n := by
  change toComplexHom (x ^ n) = _
  exact toComplexHom_pow x n

/-- Interpret the raw executable multiplication function. -/
theorem toComplexHom_mulRaw (x y : Zeta10) :
    toComplexHom (mul x y) = toComplexHom x * toComplexHom y := by
  change toComplex (mul x y) = toComplex x * toComplex y
  exact toComplex_mul x y

/-- Interpret integer coefficients as scalar Complex numbers. -/
theorem toComplexHom_ofInt (n : Int) : toComplexHom (ofInt n) = (n : ℂ) :=
  by simp [toComplexHom, toComplex, ofInt]

end TessellaExact.Zeta10
