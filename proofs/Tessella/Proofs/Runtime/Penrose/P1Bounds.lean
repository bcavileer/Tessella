module

public import Tessella.Native.Entry
public import Tessella.Proofs.Runtime.Penrose.P2Bounds
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P1 conversion guards

Exact arithmetic is arbitrary precision. These bounds describe the explicit
checks before conversion to fixed-width integers for floating-point output.
-/

public section

namespace Tessella.Exact.P1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- Both exact level-scale sequences fit the conversion guard through depth 24. -/
theorem levelScales_safe_through_depth (n : Nat) (hn : n ≤ 24) :
    safePoint (Zeta10.pow inflation n) = true ∧
      safePoint (Zeta10.pow deflation n) = true := by
  interval_cases n <;> constructor <;> decide

private theorem product_bound (a b x y : Int) (ha : 0 ≤ a)
    (hx : -a ≤ x ∧ x ≤ a) (hy : -b ≤ y ∧ y ≤ b) :
    -(a * b) ≤ x * y ∧ x * y ≤ a * b := by
  have h : |x * y| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr hx) (abs_le.mpr hy) (abs_nonneg _) ha
  exact abs_le.mp h

private theorem mul_bound (x y : Zeta10) (a b : Int) (ha : 0 ≤ a)
    (hx : P2.CoordinateBound a x) (hy : P2.CoordinateBound b y) :
    P2.CoordinateBound (8 * a * b) (x * y) := by
  rcases hx with ⟨hx0, hx0', hx1, hx1', hx2, hx2', hx3, hx3'⟩
  rcases hy with ⟨hy0, hy0', hy1, hy1', hy2, hy2', hy3, hy3'⟩
  have h00 := product_bound a b x.c0 y.c0 ha ⟨hx0, hx0'⟩ ⟨hy0, hy0'⟩
  have h01 := product_bound a b x.c0 y.c1 ha ⟨hx0, hx0'⟩ ⟨hy1, hy1'⟩
  have h02 := product_bound a b x.c0 y.c2 ha ⟨hx0, hx0'⟩ ⟨hy2, hy2'⟩
  have h03 := product_bound a b x.c0 y.c3 ha ⟨hx0, hx0'⟩ ⟨hy3, hy3'⟩
  have h10 := product_bound a b x.c1 y.c0 ha ⟨hx1, hx1'⟩ ⟨hy0, hy0'⟩
  have h11 := product_bound a b x.c1 y.c1 ha ⟨hx1, hx1'⟩ ⟨hy1, hy1'⟩
  have h12 := product_bound a b x.c1 y.c2 ha ⟨hx1, hx1'⟩ ⟨hy2, hy2'⟩
  have h13 := product_bound a b x.c1 y.c3 ha ⟨hx1, hx1'⟩ ⟨hy3, hy3'⟩
  have h20 := product_bound a b x.c2 y.c0 ha ⟨hx2, hx2'⟩ ⟨hy0, hy0'⟩
  have h21 := product_bound a b x.c2 y.c1 ha ⟨hx2, hx2'⟩ ⟨hy1, hy1'⟩
  have h22 := product_bound a b x.c2 y.c2 ha ⟨hx2, hx2'⟩ ⟨hy2, hy2'⟩
  have h23 := product_bound a b x.c2 y.c3 ha ⟨hx2, hx2'⟩ ⟨hy3, hy3'⟩
  have h30 := product_bound a b x.c3 y.c0 ha ⟨hx3, hx3'⟩ ⟨hy0, hy0'⟩
  have h31 := product_bound a b x.c3 y.c1 ha ⟨hx3, hx3'⟩ ⟨hy1, hy1'⟩
  have h32 := product_bound a b x.c3 y.c2 ha ⟨hx3, hx3'⟩ ⟨hy2, hy2'⟩
  have h33 := product_bound a b x.c3 y.c3 ha ⟨hx3, hx3'⟩ ⟨hy3, hy3'⟩
  change P2.CoordinateBound (8 * a * b) (Zeta10.mul x y)
  rw [show 8 * a * b = 8 * (a * b) by ring]
  simp only [P2.CoordinateBound, Zeta10.mul] at *
  repeat' constructor
  all_goals omega

private theorem rotate_bound (n : Nat) (x : Zeta10) (a : Int)
    (hx : P2.CoordinateBound a x) :
    P2.CoordinateBound (2 ^ n * a) (Zeta10.rotate n x) := by
  induction n with
  | zero => simpa [Zeta10.rotate] using hx
  | succ n ih =>
      simp only [Zeta10.rotate, pow_succ]
      have heq : (2 : Int) ^ n * 2 * a = 2 * ((2 : Int) ^ n * a) := by ring
      rw [heq]
      simp only [P2.CoordinateBound, Zeta10.rotateStep] at ih ⊢
      omega

private theorem child_bound (parent : PatchTile) (s offset : Zeta10) (kind : Kind)
    (rotation : Nat) (candidate : Bool) (b m : Int) (hm : 0 ≤ m)
    (hp : P2.CoordinateBound b parent.center) (hr : parent.rotation ≤ 9)
    (hs : P2.CoordinateBound m s) (ho : P2.CoordinateBound 10 offset) :
    P2.CoordinateBound (b + 40960 * m) (child parent s kind offset rotation candidate).center ∧
      (child parent s kind offset rotation candidate).rotation < 10 := by
  have hpow : (2 : Int) ^ parent.rotation ≤ 512 := by
    interval_cases h : parent.rotation <;> norm_num
  have hmul := mul_bound s offset m 10 hm hs ho
  have hrot := rotate_bound parent.rotation (s * offset) (8 * m * 10) hmul
  have hmax : (2 : Int) ^ parent.rotation * (8 * m * 10) ≤ 40960 * m := by
    nlinarith [mul_nonneg (show 512 - (2 : Int) ^ parent.rotation ≥ 0 by omega) hm]
  have hrot' := P2.coordinateBound_mono hrot hmax
  constructor
  · change P2.CoordinateBound (b + 40960 * m)
      (Zeta10.add parent.center (Zeta10.rotate parent.rotation (s * offset)))
    simp only [P2.CoordinateBound, Zeta10.add] at hp hrot' ⊢
    omega
  · change (parent.rotation + rotation) % 10 < 10
    exact Nat.mod_lt _ (by decide)

private theorem children_bound (p : PatchTile) (s : Zeta10) (b m : Int) (hm : 0 ≤ m)
    (hp : P2.CoordinateBound b p.center) (hr : p.rotation ≤ 9)
    (hs : P2.CoordinateBound m s) (t : PatchTile)
    (ht : t ∈ (children p s).toList) :
    P2.CoordinateBound (b + 40960 * m) t.center ∧ t.rotation < 10 := by
  rcases p with ⟨k, z, r, c⟩
  cases k with
  | pent =>
    simp [children, Std.Legacy.Range.forIn_eq_forIn_range', List.range'_succ] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply child_bound <;> first | assumption | decide
  | star =>
    simp [children, star_beq_star] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply child_bound <;> first | assumption | decide
  | boat =>
    simp [children, boat_beq_star] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply child_bound <;> first | assumption | decide
  | diamond =>
    simp [children] at ht
    rcases ht with rfl | rfl | rfl
    all_goals apply child_bound <;> first | assumption | decide

/-- Substitution paths, allowing the candidate flag to change during deduplication. -/
inductive SubstitutionPath : Nat → PatchTile → Prop where
  | seed : SubstitutionPath 0 ⟨Kind.star, Zeta10.zero, 0, false⟩
  | child {n : Nat} {p t : PatchTile} (hp : SubstitutionPath n p)
      (level : Nat) (hl : level ≤ 23)
      (ht : t ∈ (children p (Zeta10.pow inflation level)).toList) :
      SubstitutionPath (n + 1) t
  | retag {n : Nat} {p : PatchTile} (hp : SubstitutionPath n p) (candidate : Bool) :
      SubstitutionPath n {p with candidate := candidate}

private theorem substitution_path_bound {n : Nat} {t : PatchTile} (h : SubstitutionPath n t) :
    P2.CoordinateBound (Int.ofNat n * (40960 * 1000000000000)) t.center ∧
      t.rotation < 10 := by
  induction h with
  | seed =>
    constructor <;> decide
  | @child n p t hp level hl ht ih =>
    have hs := (levelScales_safe_through_depth level (by omega)).1
    have hb : P2.CoordinateBound 1000000000000 (Zeta10.pow inflation level) := by
      simp only [safePoint, safeCoefficient, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [P2.CoordinateBound]
      omega
    have hh := children_bound p _ _ _ (by decide) ih.1 (by omega) hb t ht
    have heq : Int.ofNat (n + 1) * (40960 * 1000000000000) =
        Int.ofNat n * (40960 * 1000000000000) + 40960 * 1000000000000 := by
      change ((n + 1 : Nat) : Int) * _ = _
      rw [Int.natCast_add]
      change (Int.ofNat n + 1) * _ = _
      ring
    rw [heq]
    exact hh
  | retag hp candidate ih => exact ih

/-- Every substitution-path center fits signed 64 bits through depth 24. -/
theorem substitution_path_int64 {n : Nat} {t : PatchTile}
    (h : SubstitutionPath n t) (hn : n ≤ 24) :
    P2.CoordinateBound (2 ^ 63 - 1) t.center := by
  apply P2.coordinateBound_mono (substitution_path_bound h).1
  have : (Int.ofNat n) ≤ 24 := Int.ofNat_le.mpr hn
  norm_num
  omega

private theorem base_vertices_bound (kind : Kind) :
    ∀ v ∈ (baseOutline kind).toList, P2.CoordinateBound 10 v := by
  cases kind <;> simp [baseOutline, pentOutline, starOutline, boatOutline] <;> decide

/-- Every exact outline vertex on a bounded substitution path fits signed 64 bits. -/
theorem substitution_path_vertices_int64 {n : Nat} {t : PatchTile}
    (h : SubstitutionPath n t) (hn : n ≤ 24) :
    ∀ point ∈ (outline t Zeta10.one).toList,
      P2.CoordinateBound (2 ^ 63 - 1) point := by
  intro point hpoint
  simp only [outline, Array.toList_map, List.mem_map] at hpoint
  obtain ⟨v, hv, rfl⟩ := hpoint
  have hv' := base_vertices_bound t.kind v hv
  have hs : P2.CoordinateBound 1 Zeta10.one := by decide
  have hmul := mul_bound Zeta10.one v 1 10 (by decide) hs hv'
  have hrot := rotate_bound t.rotation (Zeta10.one * v) (8 * 1 * 10) hmul
  have hrot' := (substitution_path_bound h).2
  have hpow : (2 : Int) ^ t.rotation ≤ 512 := by
    interval_cases h : t.rotation <;> norm_num
  have hrotBound := P2.coordinateBound_mono hrot (show
    (2 : Int) ^ t.rotation * (8 * 1 * 10) ≤ 40960 by omega)
  have hcenter := (substitution_path_bound h).1
  have hn' : (Int.ofNat n) ≤ 24 := Int.ofNat_le.mpr hn
  change P2.CoordinateBound (2 ^ 63 - 1)
    (Zeta10.add t.center (Zeta10.rotate t.rotation (Zeta10.one * v)))
  simp only [P2.CoordinateBound, Zeta10.add] at hcenter hrotBound ⊢
  norm_num at *
  omega

theorem safeCoefficient_int64 (n : Int) (h : safeCoefficient n = true) :
    Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt := by
  simp only [safeCoefficient, Bool.and_eq_true, decide_eq_true_eq] at h
  have hmin : Int64.minValue.toInt ≤ (-1000000000000 : Int) := by decide
  have hmax : (1000000000000 : Int) ≤ Int64.maxValue.toInt := by decide
  constructor <;> omega

theorem safePoint_int64 (p : Zeta10) (h : safePoint p = true) :
    (Int64.minValue.toInt ≤ p.c0 ∧ p.c0 ≤ Int64.maxValue.toInt) ∧
    (Int64.minValue.toInt ≤ p.c1 ∧ p.c1 ≤ Int64.maxValue.toInt) ∧
    (Int64.minValue.toInt ≤ p.c2 ∧ p.c2 ≤ Int64.maxValue.toInt) ∧
    (Int64.minValue.toInt ≤ p.c3 ∧ p.c3 ≤ Int64.maxValue.toInt) := by
  simp only [safePoint, Bool.and_eq_true] at h
  exact ⟨safeCoefficient_int64 _ h.1.1.1, safeCoefficient_int64 _ h.1.1.2,
    safeCoefficient_int64 _ h.1.2, safeCoefficient_int64 _ h.2⟩

/-- The two sums used to guess exact bucket indices also fit before conversion. -/
theorem safePoint_bucket_int64 (p : Zeta10) (h : safePoint p = true) :
    (Int64.minValue.toInt ≤ p.c0 - p.c2 ∧ p.c0 - p.c2 ≤ Int64.maxValue.toInt) ∧
    (Int64.minValue.toInt ≤ p.c2 + p.c3 ∧ p.c2 + p.c3 ≤ Int64.maxValue.toInt) ∧
    (Int64.minValue.toInt ≤ -p.c3 ∧ -p.c3 ≤ Int64.maxValue.toInt) := by
  simp only [safePoint, safeCoefficient, Bool.and_eq_true, decide_eq_true_eq] at h
  have hmin : Int64.minValue.toInt ≤ (-2000000000000 : Int) := by decide
  have hmax : (2000000000000 : Int) ≤ Int64.maxValue.toInt := by decide
  omega

/-- A successful render checks every exact vertex before converting it. -/
theorem render_points_safe (radius : Float) (tiles : Array PatchTile) (result : FloatArray)
    (h : Tessella.Native.P1.render radius tiles = some result) :
    ∀ tile ∈ tiles.toList, ∀ point ∈ (outline tile Zeta10.one).toList, safePoint point = true := by
  have hs : outputPointsSafe tiles = true := by
    cases ht : outputPointsSafe tiles with
    | false => simp [Tessella.Native.P1.render, ht] at h
    | true => rfl
  simpa only [outputPointsSafe, List.all_eq_true] using hs

end Tessella.Exact.P1
