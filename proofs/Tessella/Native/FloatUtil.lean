module

/-!
# Allocation-free integer to {name}`Float` conversion and shared host-box guards

{name}`Float.ofNat` and {name}`Float.ofInt` go through {name}`Float.ofScientific`, whose generated
code compares its input with the literal {lean}`2^53`. On a 32-bit target (such as
WebAssembly) that literal is a heap-allocated big number, created and freed on
every call. Converting through a fixed-width integer avoids it. Callers must
ensure that the value fits the relevant integer type; large cyclotomic
conversion sums use {name}`Float.ofInt` instead.

Float literals such as {lean}`3.0` are built with {name}`Float.ofScientific` too. Lean lifts
them into once-computed constants only where a function is compiled on its own;
where it is inlined into a loop they are rebuilt on every iteration. Hot loops
therefore write {lit}`floatOfNat 3` instead of {lit}`3.0`.
-/

public section

namespace Tessella.Native

/-- {name}`Float.ofInt` for values that fit in an {name}`Int64`. -/
@[expose, inline] def floatOfInt (n : Int) : Float :=
  (Int64.ofInt n).toFloat

/-- {name}`Float.ofNat` for values that fit in a {name}`UInt64`. -/
@[expose, inline] def floatOfNat (n : Nat) : Float :=
  n.toUInt64.toFloat

/-- Every input is finite, so no NaN or infinity reaches the generators. -/
@[expose] def allFinite (values : List Float) : Bool := values.all Float.isFinite

/-- Axis-aligned host-space box used for Float viewport pruning. -/
structure FloatBox where
  minX : Float
  minY : Float
  maxX : Float
  maxY : Float

end Tessella.Native
