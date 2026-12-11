module

/-!
# Allocation-free integer to `Float` conversion

`Float.ofNat` and `Float.ofInt` go through `Float.ofScientific`, whose generated
code compares its input with the literal `2^53`. On a 32-bit target (such as
WebAssembly) that literal is a heap-allocated big number, created and freed on
every call. Converting through a fixed-width integer avoids it. Both helpers
agree with the originals whenever the value fits in 63 bits, which every
coordinate and count in the exact generators does.

Float literals such as `3.0` are built with `Float.ofScientific` too. Lean lifts
them into once-computed constants only where a function is compiled on its own;
where it is inlined into a loop they are rebuilt on every iteration. Hot loops
therefore write `floatOfNat 3` instead of `3.0`.
-/

public section

namespace TessellaExact

/-- `Float.ofInt` for values that fit in an `Int64`. -/
@[expose, inline] def floatOfInt (n : Int) : Float :=
  (Int64.ofInt n).toFloat

/-- `Float.ofNat` for values that fit in a `UInt64`. -/
@[expose, inline] def floatOfNat (n : Nat) : Float :=
  n.toUInt64.toFloat

end TessellaExact
