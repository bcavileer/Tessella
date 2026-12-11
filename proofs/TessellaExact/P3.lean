module

public import TessellaExact.P2

/-!
# Exact Penrose P3 generator over `ℤ[ζ₁₀]`

Uses the same `ℤ[ζ₁₀]` ring and `P2.lineMap` (`1 / φ`) as `TessellaExact.P2`,
with carrier-polymorphic `Half P`, `Kind` (`acute | gnomon`), and universal
naturality `Half.children_map` / `Half.iterateSubdivide_map`. The unrotated
exact wheel places rays at `ζ₁₀ ^ i` (`i = 0..9`), corresponding to the
trigonometric P3 wheel at `rotation = π / 10`.
-/

public section

namespace TessellaExact.P3

/-- Whether a P3 half-triangle is an acute (thin-rhombus) or gnomon (thick-rhombus) half. -/
inductive Kind where
  | acute
  | gnomon
  deriving DecidableEq, Repr, Inhabited

namespace Kind

@[expose, inline] def toNat : Kind → Nat
  | .acute => 0
  | .gnomon => 1

end Kind

/-- A P3 half-triangle over any point carrier `P`. -/
structure Half (P : Type) where
  kind : Kind
  a : P
  b : P
  c : P
  deriving DecidableEq, Repr, Inhabited

namespace Half

@[expose, inline] def map (f : P → Q) (h : Half P) : Half Q :=
  ⟨h.kind, f h.a, f h.b, f h.c⟩

/-- The two P3 Robinson subdivision branches over any interpolation `lm`. -/
@[expose, inline] def children (lm : P → P → P) (tri : Half P) : List (Half P) :=
  match tri.kind with
  | .acute =>
      let p := lm tri.a tri.b
      [⟨.acute, tri.c, p, tri.b⟩, ⟨.gnomon, p, tri.c, tri.a⟩]
  | .gnomon =>
      let q := lm tri.b tri.a
      let r := lm tri.b tri.c
      [⟨.gnomon, r, tri.c, tri.a⟩, ⟨.gnomon, q, r, tri.b⟩, ⟨.acute, r, q, tri.a⟩]

@[expose] def iterateSubdivide (lm : P → P → P) (roots : List (Half P)) :
    Nat → List (Half P)
  | 0 => roots
  | n + 1 => (iterateSubdivide lm roots n).flatMap (children lm)

@[simp] theorem children_map (f : P → Q) (lmP : P → P → P) (lmQ : Q → Q → Q)
    (h : ∀ a b, f (lmP a b) = lmQ (f a) (f b)) (tri : Half P) :
    (children lmP tri).map (map f) = children lmQ (tri.map f) := by
  cases tri with
  | mk kind a b c => cases kind <;> simp [children, map, h]

@[simp] theorem iterateSubdivide_map (f : P → Q) (lmP : P → P → P) (lmQ : Q → Q → Q)
    (h : ∀ a b, f (lmP a b) = lmQ (f a) (f b)) (roots : List (Half P)) (depth : Nat) :
    (iterateSubdivide lmP roots depth).map (map f) =
      iterateSubdivide lmQ (roots.map (map f)) depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
      simp only [iterateSubdivide, ← ih, List.map_flatMap, List.flatMap_map]
      congr 1
      funext tri
      exact children_map f lmP lmQ h tri

end Half

abbrev ExactHalf := Half Zeta10

@[expose] def children (tri : ExactHalf) : List ExactHalf :=
  Half.children P2.lineMap tri

@[expose] def wheelHalf (radius : Int) (i : Nat) : ExactHalf :=
  let b := Zeta10.scale (Zeta10.pow Zeta10.zeta i) radius
  let c := Zeta10.scale (Zeta10.pow Zeta10.zeta (i + 1)) radius
  if i % 2 = 0 then ⟨.acute, Zeta10.zero, c, b⟩ else ⟨.acute, Zeta10.zero, b, c⟩

@[expose] def initialWheel (radius : Int) : List ExactHalf :=
  (List.range 10).map (wheelHalf radius)

@[expose] def Half.rotate (k : Nat) (half : ExactHalf) : ExactHalf :=
  half.map (Zeta10.rotate k)

@[expose] def rotatedWheel (k : Nat) (radius : Int) : List ExactHalf :=
  (initialWheel radius).map (Half.rotate k)

@[expose] def subdivide (halves : List ExactHalf) : List ExactHalf :=
  halves.flatMap children

@[expose] def generateHalves (radius : Int) (depth : Nat) : List ExactHalf :=
  Half.iterateSubdivide P2.lineMap (initialWheel radius) depth

@[expose] def generateHalvesRotated (k : Nat) (radius : Int) (depth : Nat) :
    List ExactHalf :=
  Half.iterateSubdivide P2.lineMap (rotatedWheel k radius) depth

theorem generateHalvesRotated_eq_map (k : Nat) (radius : Int) (depth : Nat) :
    generateHalvesRotated k radius depth =
      (generateHalves radius depth).map (Half.rotate k) :=
  (Half.iterateSubdivide_map (Zeta10.rotate k) P2.lineMap P2.lineMap
    (fun a b => (P2.lineMap_rotate k a b).symm) (initialWheel radius) depth).symm

@[expose, inline] def intersectsBox (half : ExactHalf) (box : P2.FloatBox) : Bool :=
  let aX := half.a.toFloatRe
  let aY := half.a.toFloatIm
  let bX := half.b.toFloatRe
  let bY := half.b.toFloatIm
  let cX := half.c.toFloatRe
  let cY := half.c.toFloatIm
  !(max (max aX bX) cX < box.minX ||
    box.maxX < min (min aX bX) cX ||
    max (max aY bY) cY < box.minY ||
    box.maxY < min (min aY bY) cY)

@[expose] def subdividePruned (halves : List ExactHalf) (box : P2.FloatBox) : List ExactHalf :=
  (subdivide halves).filter (fun half => intersectsBox half box)

@[expose] def generateHalvesPrunedRotated
    (k : Nat) (radius : Int) (depth : Nat) (box : P2.FloatBox) : List ExactHalf :=
  match depth with
  | 0 => rotatedWheel k radius
  | n + 1 => subdividePruned (generateHalvesPrunedRotated k radius n box) box

theorem generateHalvesPrunedRotated_subset (k : Nat) (radius : Int) (depth : Nat)
    (box : P2.FloatBox) :
    ∀ x, x ∈ generateHalvesPrunedRotated k radius depth box →
      x ∈ generateHalvesRotated k radius depth := by
  induction depth with
  | zero => intro x hx; exact hx
  | succ n ih =>
      intro x hx
      simp only [generateHalvesPrunedRotated, subdividePruned, subdivide,
        List.mem_filter, List.mem_flatMap] at hx
      obtain ⟨⟨y, hy, hxy⟩, _⟩ := hx
      simp only [generateHalvesRotated, Half.iterateSubdivide, List.mem_flatMap]
      exact ⟨y, ih y hy, hxy⟩

end TessellaExact.P3
