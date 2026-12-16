module

public import Tessella.Exact.Tilings.Penrose.P2
public import Tessella.Native.Tilings.Penrose.P2
import Mathlib.Tactic.IntervalCases

/-!
# Coefficient bounds for the unit P2 wheel

The Float-box-pruned rotated generator retains only halves from the unpruned
generator. A unit wheel has coefficients bounded by 1 for the ten rotations
accepted by the native entry point, and each subdivision increases the bound
by at most a factor of 7. These conservative bounds also cover every
intermediate operation of {lit}`lineMap`.
-/

public section

namespace Tessella.Exact.P2

@[expose] def CoordinateBound (bound : Int) (z : Zeta10) : Prop :=
  -bound ≤ z.c0 ∧ z.c0 ≤ bound ∧
  -bound ≤ z.c1 ∧ z.c1 ≤ bound ∧
  -bound ≤ z.c2 ∧ z.c2 ≤ bound ∧
  -bound ≤ z.c3 ∧ z.c3 ≤ bound

@[expose] def HalfBound (bound : Int) (half : ExactHalf) : Prop :=
  CoordinateBound bound half.a ∧ CoordinateBound bound half.b ∧
    CoordinateBound bound half.c

instance (bound : Int) (z : Zeta10) : Decidable (CoordinateBound bound z) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

instance (bound : Int) (half : ExactHalf) : Decidable (HalfBound bound half) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem coordinateBound_mono {a b : Int} {z : Zeta10}
    (h : CoordinateBound a z) (hab : a ≤ b) : CoordinateBound b z := by
  simp only [CoordinateBound] at h ⊢
  omega

theorem lineMap_bound {bound : Int} {a b : Zeta10}
    (ha : CoordinateBound bound a) (hb : CoordinateBound bound b) :
    CoordinateBound (7 * bound) (lineMap a b) := by
  simp only [CoordinateBound, lineMap] at ha hb ⊢
  omega

theorem children_bound {bound : Int} {half : ExactHalf}
    (hbound : 0 ≤ bound) (h : HalfBound bound half) :
    ∀ child ∈ children half, HalfBound (7 * bound) child := by
  obtain ⟨ha, hb, hc⟩ := h
  have ha' := coordinateBound_mono ha (by omega : bound ≤ 7 * bound)
  have hb' := coordinateBound_mono hb (by omega : bound ≤ 7 * bound)
  have hc' := coordinateBound_mono hc (by omega : bound ≤ 7 * bound)
  have hab := lineMap_bound ha hb
  have hbc := lineMap_bound hb hc
  have hca := lineMap_bound hc ha
  cases hk : half.kind <;>
    simp [children, Half.children, hk, HalfBound, ha', hb', hc', hab, hbc, hca]

theorem rotatedWheel_bound (k : Nat) (hk : k ≤ 9) :
    ∀ half ∈ rotatedWheel k 1, HalfBound 1 half := by
  interval_cases k <;> decide

theorem generateHalvesRotated_bound (k depth : Nat) (hk : k ≤ 9) :
    ∀ half ∈ generateHalvesRotated k 1 depth,
      HalfBound ((7 : Int) ^ depth) half := by
  induction depth with
  | zero =>
      simpa [generateHalvesRotated, Half.iterateSubdivide] using rotatedWheel_bound k hk
  | succ depth ih =>
      intro half hhalf
      simp only [generateHalvesRotated, Half.iterateSubdivide, List.mem_flatMap] at hhalf
      obtain ⟨parent, hparent, hchild⟩ := hhalf
      have h := children_bound (by positivity) (ih parent hparent) half hchild
      simpa [pow_succ, mul_comm] using h

theorem generateHalvesPrunedRotated_bound (k depth : Nat) (hk : k ≤ 9)
    (box : Tessella.Native.FloatBox) :
    ∀ half ∈ Tessella.Native.P2.generateHalvesPrunedRotated k 1 depth box,
      HalfBound ((7 : Int) ^ depth) half := by
  intro half hhalf
  exact generateHalvesRotated_bound k depth hk half
    (Tessella.Native.P2.generateHalvesPrunedRotated_subset k 1 depth box half hhalf)

def Int64Safe (n : Int) : Prop :=
  -(2 ^ 63) ≤ n ∧ n < 2 ^ 63

/-- Every subtraction and partial sum in the implementation of {name}`lineMap`. -/
def LineMapInt64Safe (a b : Zeta10) : Prop :=
  let d0 := b.c0 - a.c0
  let d1 := b.c1 - a.c1
  let d2 := b.c2 - a.c2
  let d3 := b.c3 - a.c3
  Int64Safe d0 ∧ Int64Safe d1 ∧ Int64Safe d2 ∧ Int64Safe d3 ∧
  Int64Safe (a.c0 + d1) ∧ Int64Safe (a.c0 + d1 - d3) ∧
  Int64Safe (a.c1 - d1) ∧ Int64Safe (a.c1 - d1 + d2) ∧
  Int64Safe (a.c1 - d1 + d2 + d3) ∧
  Int64Safe (a.c2 + d0) ∧ Int64Safe (a.c2 + d0 + d1) ∧
  Int64Safe (a.c2 + d0 + d1 - d2) ∧
  Int64Safe (a.c3 - d0) ∧ Int64Safe (a.c3 - d0 + d2)

theorem lineMap_intermediates_safe {bound : Int} {a b : Zeta10}
    (ha : CoordinateBound bound a) (hb : CoordinateBound bound b)
    (hmax : 7 * bound < 2 ^ 63) : LineMapInt64Safe a b := by
  simp only [LineMapInt64Safe, Int64Safe, CoordinateBound] at ha hb ⊢
  omega

theorem native_depth_bound (depth : Nat) (hdepth : depth ≤ 16) :
    (7 : Int) ^ depth ≤ 7 ^ 16 := by
  interval_cases depth <;> norm_num

/-- Every retained half has signed-64-bit coefficients through depth 16. -/
theorem native_halves_int64_safe (k depth : Nat) (hk : k ≤ 9) (hd : depth ≤ 16)
    (box : Tessella.Native.FloatBox) :
    ∀ half ∈ Tessella.Native.P2.generateHalvesPrunedRotated k 1 depth box,
      HalfBound (2 ^ 63 - 1) half := by
  intro half hhalf
  obtain ⟨ha, hb, hc⟩ := generateHalvesPrunedRotated_bound k depth hk box half hhalf
  have hbound : (7 : Int) ^ depth ≤ 2 ^ 63 - 1 := by
    have h := native_depth_bound depth hd
    norm_num at h ⊢
    omega
  exact ⟨coordinateBound_mono ha hbound, coordinateBound_mono hb hbound,
    coordinateBound_mono hc hbound⟩

/-- Each interpolation in the next subdivision has signed-64-bit intermediates. -/
theorem native_subdivision_intermediates_safe (k depth : Nat)
    (hk : k ≤ 9) (hd : depth < 16) (box : Tessella.Native.FloatBox) :
    ∀ half ∈ Tessella.Native.P2.generateHalvesPrunedRotated k 1 depth box,
      LineMapInt64Safe half.a half.b ∧ LineMapInt64Safe half.b half.c ∧
        LineMapInt64Safe half.c half.a := by
  intro half hhalf
  obtain ⟨ha, hb, hc⟩ := generateHalvesPrunedRotated_bound k depth hk box half hhalf
  have hmax : 7 * (7 : Int) ^ depth < 2 ^ 63 := by
    have h := native_depth_bound (depth + 1) (by omega)
    rw [pow_succ] at h
    norm_num at h ⊢
    omega
  exact ⟨lineMap_intermediates_safe ha hb hmax, lineMap_intermediates_safe hb hc hmax,
    lineMap_intermediates_safe hc ha hmax⟩

end Tessella.Exact.P2
