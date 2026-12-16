module

public import Tessella.Exact.Tilings.Periodic.Wgsl
public import Tessella.Proofs.Core.Algebra.QuadraticInt
import Mathlib.Tactic.Ring

/-!
# Idealized semantics of periodic shader expressions

These results interpret the AST over mathematical integers and reals. They do
not prove that WGSL integer arithmetic avoids overflow, that the printer emits
equivalent code, or that GPU floating-point operations are exact.
-/

public section

namespace Tessella.Exact.PeriodicWgsl

abbrev Denotation : ShaderType → Type
  | .i32 => Int
  | .f32 => ℝ
  | .vec2 => ℝ × ℝ

noncomputable def eval (i j : Int) (halfSize : ℝ) : {type : ShaderType} →
    Expr type → Denotation type
  | _, .i => i
  | _, .j => j
  | _, .int value => value
  | _, .iadd left right => eval i j halfSize left + eval i j halfSize right
  | _, .imul left right => eval i j halfSize left * eval i j halfSize right
  | _, .toFloat value => (eval i j halfSize value : ℝ)
  | _, .sqrtThree => √(3 : ℝ)
  | _, .sqrtRadicand value => √(value : ℝ)
  | _, .halfSize => halfSize
  | _, .fadd left right => eval i j halfSize left + eval i j halfSize right
  | _, .fmul left right => eval i j halfSize left * eval i j halfSize right
  | _, .fneg value => -eval i j halfSize value
  | _, .vec x y => (eval i j halfSize x, eval i j halfSize y)

theorem quadratic_eval (i j : Int) (halfSize : ℝ) (vertex u v : QuadraticInt 3) :
    eval i j halfSize (quadratic vertex u v) =
      (vertex + (u.scale i + v.scale j)).toReal := by
  simp only [eval, quadratic, coefficient]
  change _ = QuadraticInt.toReal
    (QuadraticInt.add vertex (QuadraticInt.add (u.scale i) (v.scale j)))
  rw [QuadraticInt.toReal_add, QuadraticInt.toReal_add,
    QuadraticInt.toReal_scale, QuadraticInt.toReal_scale]
  simp only [QuadraticInt.toReal]
  push_cast
  ring

theorem periodicQuadratic_eval (d : Nat) (i j : Int) (halfSize : ℝ)
    (vertex u v : QuadraticInt (Int.ofNat d)) :
    eval i j halfSize (periodicQuadratic vertex u v) =
      (vertex + (u.scale i + v.scale j)).toReal := by
  simp only [eval, periodicQuadratic, coefficient]
  change _ = QuadraticInt.toReal
    (QuadraticInt.add vertex (QuadraticInt.add (u.scale i) (v.scale j)))
  rw [QuadraticInt.toReal_add, QuadraticInt.toReal_add,
    QuadraticInt.toReal_scale, QuadraticInt.toReal_scale]
  simp only [QuadraticInt.toReal]
  simp only [Int.toNat]
  have root_cast : √((Int.ofNat d : Int) : ℝ) = √(d : ℝ) := by
    congr 1
  rw [root_cast]
  push_cast
  ring

theorem hexVertex_eval (i j : Int) (halfSize : ℝ) (vertex : PointQ 3) (pointy : Bool) :
    eval i j halfSize (hexVertex vertex pointy) =
      PeriodicGenerator.hexOrient Neg.neg pointy
        (halfSize * (vertex + hexagonalSpec.cellOffset i j).x.toReal)
        (halfSize * (vertex + hexagonalSpec.cellOffset i j).y.toReal) := by
  change eval i j halfSize (hexVertex vertex pointy) =
    PeriodicGenerator.hexOrient Neg.neg pointy
      (halfSize * (vertex.x + (hexagonalSpec.latticeU.x.scale i +
        hexagonalSpec.latticeV.x.scale j)).toReal)
      (halfSize * (vertex.y + (hexagonalSpec.latticeU.y.scale i +
        hexagonalSpec.latticeV.y.scale j)).toReal)
  cases pointy <;>
    simp [hexVertex, PeriodicGenerator.hexOrient, eval, quadratic_eval]

theorem hexVertex_i32Safe (i j : Int) (pointy : Bool) (vertex : PointQ 3)
    (hi : -1000000 ≤ i ∧ i ≤ 1000000) (hj : -1000000 ≤ j ∧ j ≤ 1000000)
    (hv : vertex ∈ (hexagonalSpec.cellTiles[0]'(by decide)).vertices) :
    i32Safe i j (hexVertex vertex pointy) := by
  simp [hexagonalSpec, p3, q3] at hv
  rcases hv with h | h | h | h | h | h <;> subst vertex <;>
    cases pointy <;>
    simp [hexVertex, PeriodicGenerator.hexOrient, quadratic, coefficient,
      i32Safe, fitsI32, evalInt, hexagonalSpec, p3, q3] <;> omega

end Tessella.Exact.PeriodicWgsl
