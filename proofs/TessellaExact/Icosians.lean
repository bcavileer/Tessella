module

public import TessellaExact.E8Roots

/-!
# Integral golden-ratio arithmetic and the icosian order

`ZPhi` represents `a + b phi`, with `phi^2 = phi + 1`. Icosians use
coefficients in the order basis
`1, i, (1+i+j+k)/2, ((1-phi)+phi*i+k)/2`.
Quaternion numerators are doubled; they are not order coefficients.
-/

public section

namespace TessellaExact

structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr, Inhabited

instance : BEq ZPhi := ⟨fun x y => x.a == y.a && x.b == y.b⟩

theorem ZPhi.beq_iff_eq (x y : ZPhi) : (x == y) = true ↔ x = y := by
  change (x.a == y.a && x.b == y.b) = true ↔ x = y
  cases x; cases y
  simp only [Bool.and_eq_true, _root_.beq_iff_eq, ZPhi.mk.injEq]

instance : LawfulBEq ZPhi where
  rfl := (ZPhi.beq_iff_eq _ _).mpr rfl
  eq_of_beq h := (ZPhi.beq_iff_eq _ _).mp h

namespace ZPhi

@[expose] def zero : ZPhi := ⟨0, 0⟩
@[expose] def one : ZPhi := ⟨1, 0⟩
@[expose] def phi : ZPhi := ⟨0, 1⟩
@[expose] def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
@[expose] def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
@[expose] def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
@[expose] def sub (x y : ZPhi) : ZPhi := add x (neg y)
@[expose] def mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
@[expose] def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩
@[expose] def pow (x : ZPhi) : Nat → ZPhi
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Mul ZPhi := ⟨mul⟩
instance : Pow ZPhi Nat := ⟨pow⟩

theorem phi_squared : phi * phi = phi + one := rfl
theorem phi_inverse : phi * (phi - one) = one := rfl

end ZPhi

structure Phi4 where
  c0 : ZPhi
  c1 : ZPhi
  c2 : ZPhi
  c3 : ZPhi
  deriving DecidableEq, Repr, Inhabited

instance : BEq Phi4 :=
  ⟨fun x y => x.c0 == y.c0 && x.c1 == y.c1 && x.c2 == y.c2 && x.c3 == y.c3⟩

theorem Phi4.beq_iff_eq (x y : Phi4) : (x == y) = true ↔ x = y := by
  change (x.c0 == y.c0 && x.c1 == y.c1 && x.c2 == y.c2 && x.c3 == y.c3) = true ↔ x = y
  cases x; cases y
  simp only [Bool.and_eq_true, _root_.beq_iff_eq, Phi4.mk.injEq, and_assoc]

instance : LawfulBEq Phi4 where
  rfl := (Phi4.beq_iff_eq _ _).mpr rfl
  eq_of_beq h := (Phi4.beq_iff_eq _ _).mp h

namespace Phi4

@[expose] def zero : Phi4 := ⟨0, 0, 0, 0⟩
@[expose] def add (x y : Phi4) : Phi4 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
@[expose] def neg (x : Phi4) : Phi4 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
@[expose] def scale (s : ZPhi) (x : Phi4) : Phi4 :=
  ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c3⟩
@[expose] def dot (x y : Phi4) : ZPhi :=
  x.c0 * y.c0 + x.c1 * y.c1 + x.c2 * y.c2 + x.c3 * y.c3
@[expose] def quaternionMul (x y : Phi4) : Phi4 :=
  ⟨x.c0*y.c0 - x.c1*y.c1 - x.c2*y.c2 - x.c3*y.c3,
   x.c0*y.c1 + x.c1*y.c0 + x.c2*y.c3 - x.c3*y.c2,
   x.c0*y.c2 - x.c1*y.c3 + x.c2*y.c0 + x.c3*y.c1,
   x.c0*y.c3 + x.c1*y.c2 - x.c2*y.c1 + x.c3*y.c0⟩

end Phi4

structure Icosian where
  coeff : Phi4
  deriving DecidableEq, Repr, Inhabited

instance : BEq Icosian := ⟨fun x y => x.coeff == y.coeff⟩

instance : LawfulBEq Icosian where
  rfl {a} := (Phi4.beq_iff_eq a.coeff a.coeff).mpr rfl
  eq_of_beq {a b} h := by
    change (a.coeff == b.coeff) = true at h
    cases a; cases b
    exact congrArg Icosian.mk (eq_of_beq h)

namespace Icosian
open ZPhi

@[expose] def zero : Icosian := ⟨Phi4.zero⟩
@[expose] def one : Icosian := ⟨⟨ZPhi.one, 0, 0, 0⟩⟩
@[expose] def add (x y : Icosian) : Icosian := ⟨Phi4.add x.coeff y.coeff⟩
@[expose] def neg (x : Icosian) : Icosian := ⟨Phi4.neg x.coeff⟩
@[expose] def sub (x y : Icosian) : Icosian := add x (neg y)
@[expose] def scale (s : ZPhi) (x : Icosian) : Icosian := ⟨Phi4.scale s x.coeff⟩

/-- Integral multiplication in the order basis, with no coordinate division. -/
@[expose] def mul (x y : Icosian) : Icosian :=
  let ⟨a,b,c,d⟩ := x.coeff
  let ⟨e,f,g,h⟩ := y.coeff
  let t := ZPhi.one - phi
  ⟨⟨a*e - b*f - t*b*g - phi*c*f - c*g - c*h - phi*d*f - d*h,
     a*f + b*e + t*b*g + t*b*h + phi*c*f + c*h - d*g,
     a*g - b*g - b*h + c*e + c*f + c*g + d*f + t*d*g,
     a*h + ofInt 2*b*g + b*h - ofInt 2*c*f + t*c*h +
       d*e - d*f + phi*d*g + t*d*h⟩⟩

@[expose] def pow (x : Icosian) : Nat → Icosian
  | 0 => one
  | n + 1 => mul (pow x n) x

instance : Zero Icosian := ⟨zero⟩
instance : One Icosian := ⟨one⟩
instance : Add Icosian := ⟨add⟩
instance : Neg Icosian := ⟨neg⟩
instance : Sub Icosian := ⟨sub⟩
instance : Mul Icosian := ⟨mul⟩
instance : Pow Icosian Nat := ⟨pow⟩

/-- Twice the ambient quaternion coordinates of an order element. -/
@[expose] def numerator (x : Icosian) : Phi4 :=
  let ⟨a,b,c,d⟩ := x.coeff
  ⟨ofInt 2*a + c + (ZPhi.one-phi)*d, ofInt 2*b + c + phi*d, c, c+d⟩

@[expose] def conjugate (x : Icosian) : Icosian :=
  let ⟨a,b,c,d⟩ := x.coeff
  ⟨⟨a+c+(ZPhi.one-phi)*d, -b, -c, -d⟩⟩

/-- The reduced quaternion norm, which is integral in this order. -/
@[expose] def norm (x : Icosian) : ZPhi :=
  let ⟨a,b,c,d⟩ := x.coeff
  a*a+b*b+c*c+d*d+a*c+(ZPhi.one-phi)*a*d+b*c+phi*b*d+c*d

@[expose] def ofE8 (n : Fin 8 → Int) : Icosian :=
  ⟨⟨⟨n 1+n 2-n 3, n 0-n 1+n 6-n 7⟩,
     ⟨-n 3+n 4, -n 0+n 1-n 7⟩,
     ⟨-n 0+n 3-n 5, -n 0+n 7⟩,
     ⟨n 0-2*n 1+n 5, n 0⟩⟩⟩

@[expose] def simple (i : Fin 8) : Icosian :=
  ofE8 (fun j => if j = i then 1 else 0)

@[expose] def rootCoefficients (r : E8.Root) : Fin 8 → Int :=
  let x := fun i => r.getD i 0
  let s := x 0+x 1+x 2+x 3+x 4+x 5+x 6
  fun i => match i.val with
    | 0 => x 7
    | 1 => (s+5*x 7)/4
    | 2 => (s-2*x 0+7*x 7)/4
    | 3 => (x 2+x 3+x 4+x 5+x 6+5*x 7)/2
    | 4 => (x 3+x 4+x 5+x 6+4*x 7)/2
    | 5 => (x 4+x 5+x 6+3*x 7)/2
    | 6 => (x 5+x 6+2*x 7)/2
    | _ => (x 6+x 7)/2

@[expose] def half (x : ZPhi) : ZPhi := ⟨x.a/2, x.b/2⟩

/-- Untrusted decoding candidates; `unit_decoding` checks exact reconstruction. -/
@[expose] def decodeCandidate (v : Phi4) : Icosian :=
  let d := v.c3-v.c2
  ⟨⟨half (v.c0-v.c2-(ZPhi.one-phi)*d),
     half (v.c1-v.c2-phi*d), v.c2, d⟩⟩

@[expose] def signs : List Int := [-1, 1]

/-- Even permutations of four coordinates. -/
@[expose] def evenPermutations : List (Nat × Nat × Nat × Nat) :=
  [(0,1,2,3),(0,2,3,1),(0,3,1,2),(1,0,3,2),(1,2,0,3),(1,3,2,0),
   (2,0,1,3),(2,1,3,0),(2,3,0,1),(3,0,2,1),(3,1,0,2),(3,2,1,0)]

@[expose] def permute (p : Nat × Nat × Nat × Nat) (v : Phi4) : Phi4 :=
  let f := fun i => if i = 0 then v.c0 else if i = 1 then v.c1
    else if i = 2 then v.c2 else v.c3
  ⟨f p.1, f p.2.1, f p.2.2.1, f p.2.2.2⟩

/-- Doubled vertices of the normalized 600-cell: 8 + 16 + 96. -/
@[expose] def unitNumerators : List Phi4 :=
  (([⟨ofInt 2,0,0,0⟩,⟨0,ofInt 2,0,0⟩,⟨0,0,ofInt 2,0⟩,⟨0,0,0,ofInt 2⟩] : List Phi4).flatMap
    fun v => signs.map fun s => Phi4.scale (ofInt s) v) ++
  (signs.flatMap fun a => signs.flatMap fun b => signs.flatMap fun c =>
    signs.map fun d => ⟨ofInt a,ofInt b,ofInt c,ofInt d⟩) ++
  (evenPermutations.flatMap fun p => signs.flatMap fun a => signs.flatMap fun b =>
    signs.map fun c => permute p
      ⟨0,ofInt a,ofInt b*(phi-ZPhi.one),ofInt c*phi⟩)

@[expose] def units : List Icosian := unitNumerators.map decodeCandidate
@[expose] def rootShell : List Icosian := units ++ units.map (scale phi)
@[expose] def mappedRoots : List Icosian := E8.roots.map fun r => ofE8 (rootCoefficients r)

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem unit_decoding : units.map numerator = unitNumerators := by decide +kernel

theorem units_count : units.length = 120 := by decide +kernel

theorem units_nodup : units.Nodup := by decide +kernel

theorem units_norm : ∀ u ∈ units, norm u = ZPhi.one := by decide +kernel

theorem units_inverse :
    ∀ u ∈ units, conjugate u ∈ units ∧ u * conjugate u = one ∧
      conjugate u * u = one := by decide +kernel

theorem roots_correspond : mappedRoots.Perm rootShell := by decide +kernel

theorem rootShell_nodup : rootShell.Nodup := by decide +kernel

end Icosian
end TessellaExact
