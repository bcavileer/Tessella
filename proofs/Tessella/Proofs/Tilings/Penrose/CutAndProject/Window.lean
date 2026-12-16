module

public import Tessella.Exact.Tilings.Penrose.Window
public import Tessella.Proofs.Tilings.Periodic.Cover
public import Tessella.Proofs.Core.Algebra.Zeta10
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Correctness of exact five-dimensional window comparisons and enumeration. -/

public section

namespace Tessella.Exact.PenroseWindow

@[simp] theorem Grid5.get_ofFn (f : Fin 5 → Int) (j : Fin 5) :
    Grid5.ofFn f j = f j := by
  fin_cases j <;> rfl

@[ext] theorem Grid5.ext {n m : Grid5} (h : ∀ j, n j = m j) : n = m := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  cases n
  cases m
  simp_all [Grid5.get]

@[simp] theorem gridAdd_get (n m : Grid5) (j : Fin 5) :
    gridAdd n m j = n j + m j := by
  simp [gridAdd]

@[simp] theorem gridStep_get (k j : Fin 5) :
    gridStep k j = if j = k then 1 else 0 := by
  simp [gridStep]

@[simp] theorem shifted_get (n shift : Grid5) (j : Fin 5) :
    shifted n shift j = 10000 * n j + shift j := by
  simp [shifted]

theorem project_eq (n : Grid5) :
    project n = ⟨n.c0 - n.c2, n.c2 - n.c3, n.c1 - n.c2, n.c2 - n.c4⟩ := by
  apply Zeta10.ext
  all_goals
    norm_num [project, List.finRange, pageStep, Zeta10.pow, Zeta10.mul,
      Zeta10.zeta, Zeta10.one, Zeta10.zero, Zeta10.add, Zeta10.scale, Grid5.get]
    ring

/-- The cyclotomic page projection loses exactly the integer diagonal. -/
theorem project_kernel (n : Grid5) :
    project n = Zeta10.zero ↔ ∃ a : Int, n = ⟨a, a, a, a, a⟩ := by
  rw [project_eq]
  constructor
  · intro h
    have h0 := congrArg Zeta10.c0 h
    have h1 := congrArg Zeta10.c1 h
    have h2 := congrArg Zeta10.c2 h
    have h3 := congrArg Zeta10.c3 h
    dsimp [Zeta10.zero] at h0 h1 h2 h3
    refine ⟨n.c2, ?_⟩
    cases n
    dsimp at *
    congr <;> omega
  · rintro ⟨a, rfl⟩
    simp [Zeta10.zero]

theorem isNonneg_iff (q : Q5) : q.isNonneg = true ↔ 0 ≤ q.toReal := by
  refine ⟨QuadraticInt.isNonneg_sound (by norm_num) q, ?_⟩
  intro h
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 5 := by positivity
  change 0 ≤ (q.a : ℝ) + q.b * Real.sqrt 5 at h
  simp only [QuadraticInt.isNonneg, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases ha : 0 ≤ q.a
  · by_cases hb : 0 ≤ q.b
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · refine Or.inl (Or.inr ⟨ha, ?_⟩)
      have ha' : (0 : ℝ) ≤ q.a := by exact_mod_cast ha
      have hb' : (q.b : ℝ) < 0 := by exact_mod_cast not_le.mp hb
      have hle : -(q.b : ℝ) * Real.sqrt 5 ≤ q.a := by linarith
      have h0 : 0 ≤ -(q.b : ℝ) * Real.sqrt 5 :=
        mul_nonneg (by linarith) hp.le
      have hsq := mul_self_le_mul_self h0 hle
      have hbSq := congrArg (fun x : ℝ => x * (q.b : ℝ) ^ 2) hs
      have : (5 : ℝ) * q.b * q.b ≤ q.a * q.a := by nlinarith
      exact_mod_cast this
  · have ha' : (q.a : ℝ) < 0 := by exact_mod_cast not_le.mp ha
    have hb' : (0 : ℝ) ≤ q.b := by
      by_contra hb
      push Not at hb
      have hmul := mul_neg_of_neg_of_pos hb hp
      linarith
    refine Or.inr ⟨by exact_mod_cast hb', ?_⟩
    have hbSq := congrArg (fun x : ℝ => x * (q.b : ℝ) ^ 2) hs
    have : (q.a : ℝ) * q.a ≤ 5 * q.b * q.b := by
      nlinarith [mul_nonneg hb' hp.le]
    exact_mod_cast this

theorem isPos_iff (q : Q5) : q.isPos = true ↔ 0 < q.toReal := by
  refine ⟨QuadraticInt.isPos_sound (by norm_num) q, ?_⟩
  intro h
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 5 := by positivity
  change 0 < (q.a : ℝ) + q.b * Real.sqrt 5 at h
  simp only [QuadraticInt.isPos, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases ha : 0 < q.a
  · by_cases hb : 0 ≤ q.b
    · exact Or.inl (Or.inl (Or.inl ⟨ha, hb⟩))
    · refine Or.inl (Or.inr ⟨ha, ?_⟩)
      have ha' : (0 : ℝ) < q.a := by exact_mod_cast ha
      have hb' : (q.b : ℝ) < 0 := by exact_mod_cast not_le.mp hb
      have hbSq := congrArg (fun x : ℝ => x * (q.b : ℝ) ^ 2) hs
      have hm : 0 < ((q.a : ℝ) + q.b * Real.sqrt 5) *
          ((q.a : ℝ) - q.b * Real.sqrt 5) :=
        mul_pos h (by nlinarith [mul_neg_of_neg_of_pos hb' hp])
      have : (5 : ℝ) * q.b * q.b < q.a * q.a := by nlinarith
      exact_mod_cast this
  · have ha' : (q.a : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp ha
    have hb' : (0 : ℝ) < q.b := by
      by_contra hb
      push Not at hb
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hb hp.le]
    by_cases ha0 : q.a = 0
    · exact Or.inl (Or.inl (Or.inr ⟨by omega, by exact_mod_cast hb'⟩))
    · refine Or.inr ⟨by exact_mod_cast hb', ?_⟩
      have hbSq := congrArg (fun x : ℝ => x * (q.b : ℝ) ^ 2) hs
      have hm : 0 < ((q.b : ℝ) * Real.sqrt 5 + q.a) *
          ((q.b : ℝ) * Real.sqrt 5 - q.a) :=
        mul_pos (by linarith) (by nlinarith [mul_pos hb' hp])
      have : (q.a : ℝ) * q.a < 5 * q.b * q.b := by nlinarith
      exact_mod_cast this

theorem sqrt5_eq_zero_iff (a b : Int) :
    (a : ℝ) + b * Real.sqrt 5 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · simp_all
    · have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      have he : Real.sqrt 5 = ((-a / b : ℚ) : ℝ) := by
        push_cast
        field_simp
        linarith
      have hi : Irrational (Real.sqrt 5) := by
        exact_mod_cast (show Nat.Prime 5 by decide).irrational_sqrt
      exact False.elim (hi.ne_rat _ he)
  · rintro ⟨rfl, rfl⟩
    simp

theorem positiveWithTie_iff (margin derivative : Q5) :
    positiveWithTie margin derivative = true ↔
      0 < margin.toReal ∨ margin.toReal = 0 ∧ 0 < derivative.toReal := by
  have hz : margin.toReal = 0 ↔ margin.a = 0 ∧ margin.b = 0 :=
    sqrt5_eq_zero_iff _ _
  simp only [positiveWithTie]
  split
  · rename_i h
    have hm : margin.a = 0 ∧ margin.b = 0 := by simpa using h
    have he := hz.mpr hm
    simp [isPos_iff, he]
  · rename_i h
    have hm : margin.toReal ≠ 0 := by
      intro he
      have hc := hz.mp he
      simp [hc.1, hc.2] at h
    simp [isPos_iff, hm]

theorem tieDirection_layer : layer tieDirection = 0 := by decide

theorem tieDirection_transverse :
    ∀ p ∈ facePairs,
      (facetDot p.1 p.2 tieDirection).a ≠ 0 ∨
        (facetDot p.1 p.2 tieDirection).b ≠ 0 := by decide

theorem mem_coordinateRange (lo hi x : Int) (h : lo ≤ hi) :
    x ∈ coordinateRange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [coordinateRange, List.mem_map, List.mem_range]
  simp only [Int.ofNat_eq_natCast]
  constructor
  · rintro ⟨i, hi', rfl⟩
    have hnat : (Int.toNat (hi - lo) : Int) = hi - lo := Int.toNat_of_nonneg (by omega)
    omega
  · rintro ⟨hlo, hhi⟩
    have hnat : ((x - lo).toNat : Int) = x - lo :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨(x - lo).toNat, ?_, ?_⟩
    · omega
    · omega

theorem Query.valid_iff (q : Query) :
    q.valid = true ↔ ∀ j, q.min j ≤ q.max j := by
  simp [Query.valid]

theorem mem_boxPoints (q : Query) (hq : q.valid = true) (n : Grid5) :
    n ∈ boxPoints q ↔ ∀ j, q.min j ≤ n j ∧ n j ≤ q.max j := by
  have hv := Query.valid_iff q |>.mp hq
  simp only [boxPoints, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he, rfl⟩ j
    fin_cases j
    · exact (mem_coordinateRange _ _ _ (hv 0)).mp ha
    · exact (mem_coordinateRange _ _ _ (hv 1)).mp hb
    · exact (mem_coordinateRange _ _ _ (hv 2)).mp hc
    · exact (mem_coordinateRange _ _ _ (hv 3)).mp hd
    · exact (mem_coordinateRange _ _ _ (hv 4)).mp he
  · intro hn
    refine ⟨n 0, (mem_coordinateRange _ _ _ (hv 0)).mpr (hn 0),
      n 1, (mem_coordinateRange _ _ _ (hv 1)).mpr (hn 1),
      n 2, (mem_coordinateRange _ _ _ (hv 2)).mpr (hn 2),
      n 3, (mem_coordinateRange _ _ _ (hv 3)).mpr (hn 3),
      n 4, (mem_coordinateRange _ _ _ (hv 4)).mpr (hn 4), ?_⟩
    cases n
    rfl

theorem mem_tilesAt (base : Grid5) (t : Tile) :
    t ∈ tilesAt base ↔ t.base = base := by
  constructor
  · intro h
    simp only [tilesAt, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h <;> subst t <;> rfl
  · intro h
    obtain ⟨n, k, l, hkl⟩ := t
    dsimp at h
    subst n
    simp only [Fin.lt_def] at hkl
    fin_cases k <;> fin_cases l <;> norm_num [tilesAt] at *

theorem mem_generateBox_iff (q : Query) (shift : Grid5)
    (maxCandidates maxTiles : Nat) (result : Array Tile)
    (h : generateBox q shift maxCandidates maxTiles = some result) (t : Tile) :
    t ∈ result ↔ (∀ j, q.min j ≤ t.base j ∧ t.base j ≤ q.max j) ∧
      faceAccepted t.base shift t.k t.l = true := by
  unfold generateBox at h
  split at h
  · contradiction
  · rename_i hq
    have hv : q.valid = true := by
      by_contra hn
      have hf : q.valid = false := Bool.eq_false_iff.mpr hn
      simp [hf] at hq
    dsimp only at h
    split at h
    · contradiction
    · cases h
      simp only [List.mem_toArray, List.mem_flatMap, List.mem_filter, mem_tilesAt]
      constructor
      · rintro ⟨base, hb, ht, hf⟩
        rw [← ht] at hb
        exact ⟨(mem_boxPoints q hv t.base).mp hb, hf⟩
      · rintro ⟨hb, hf⟩
        exact ⟨t.base, (mem_boxPoints q hv t.base).mpr hb, rfl, hf⟩

end Tessella.Exact.PenroseWindow
