module

public import Tessella.Proofs.Tilings.Penrose.CutAndProject.Tie

/-! Constructive irrational pushes for singular five-grid shifts. -/

public section

namespace Tessella.Exact.PenroseWindow

theorem sqrt_two_not_in_qsqrt_five (a b : ℚ) :
    Real.sqrt 2 ≠ (a : ℝ) + (b : ℝ) * Real.sqrt 5 := by
  intro h
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have haSq := congrArg (fun x : ℝ => x * (b : ℝ) ^ 2) hs5
  have heSq := congrArg (fun x : ℝ => x ^ 2) h
  have hsq : (2 : ℝ) = (a : ℝ) ^ 2 + 5 * (b : ℝ) ^ 2 +
      2 * (a : ℝ) * b * Real.sqrt 5 := by nlinarith [heSq]
  by_cases hb : b = 0
  · simp only [hb, Rat.cast_zero, zero_mul, add_zero] at h
    exact irrational_sqrt_two.ne_rat a h
  · have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    by_cases ha : a = 0
    · have hs10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      have h10 : Real.sqrt 10 = ((5 * |b| : ℚ) : ℝ) := by
        have hbb : (2 : ℝ) = 5 * (b : ℝ) ^ 2 := by simpa [ha] using hsq
        have hh : |(b : ℝ)| ^ 2 = (b : ℝ) ^ 2 := sq_abs _
        have hn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg _
        push_cast
        nlinarith [abs_nonneg (b : ℝ)]
      have hi : Irrational (Real.sqrt 10) := by
        rw [irrational_sqrt_ofNat_iff]
        rintro ⟨n, hn⟩
        have hn3 : n ≤ 3 := by nlinarith
        interval_cases n <;> norm_num at hn
      exact hi.ne_rat _ h10
    · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      have h5 : Real.sqrt 5 = (((2 - a ^ 2 - 5 * b ^ 2) / (2 * a * b) : ℚ) : ℝ) := by
        push_cast
        apply (eq_div_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num) ha') hb')).mpr
        nlinarith
      have hi : Irrational (Real.sqrt 5) :=
        (show Nat.Prime 5 by decide).irrational_sqrt
      exact hi.ne_rat _ h5

/-- Every constructive push is strictly positive and outside `ℚ(√5)`. -/
theorem constructive_push_irrational (N : Nat) (a b : ℚ) :
    0 < Real.sqrt 2 / (N + 1) ∧
      Real.sqrt 2 / (N + 1) ≠ (a : ℝ) + (b : ℝ) * Real.sqrt 5 := by
  constructor
  · positivity
  · intro h
    have hd : (N : ℝ) + 1 ≠ 0 := by positivity
    have he := (div_eq_iff hd).mp h
    apply sqrt_two_not_in_qsqrt_five (a * (N + 1)) (b * (N + 1))
    push_cast
    nlinarith [he]

/-- An irrational push cannot land on an exact quadratic facet boundary. -/
theorem constructive_push_margin_ne_zero (N : Nat) (m d : Q5)
    (hd : d.a ≠ 0 ∨ d.b ≠ 0) :
    m.toReal + (Real.sqrt 2 / (N + 1)) * d.toReal ≠ 0 := by
  intro h
  let dc : ℝ := (d.a : ℝ) - d.b * Real.sqrt 5
  let D : Int := d.a ^ 2 - 5 * d.b ^ 2
  let A : Int := m.a * d.a - 5 * m.b * d.b
  let B : Int := m.b * d.a - m.a * d.b
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hd0 : d.toReal ≠ 0 := by
    intro he
    have hz := (sqrt5_eq_zero_iff d.a d.b).mp he
    rcases hd with hd | hd
    · exact hd hz.1
    · exact hd hz.2
  have hdc : dc ≠ 0 := by
    intro he
    have hz : (d.a : ℝ) + (-d.b : Int) * Real.sqrt 5 = 0 := by
      push_cast
      dsimp [dc] at he
      linarith
    have hz' := (sqrt5_eq_zero_iff d.a (-d.b)).mp hz
    rcases hd with hd | hd
    · exact hd hz'.1
    · exact hd (neg_eq_zero.mp hz'.2)
  have hnorm : d.toReal * dc = (D : ℝ) := by
    dsimp [QuadraticInt.toReal, dc, D]
    push_cast
    ring_nf
    rw [hs]
  have hD : (D : ℝ) ≠ 0 := by
    rw [← hnorm]
    exact mul_ne_zero hd0 hdc
  have hm : m.toReal * dc = (A : ℝ) + (B : ℝ) * Real.sqrt 5 := by
    dsimp [QuadraticInt.toReal, dc, A, B]
    push_cast
    ring_nf
    rw [hs]
    ring
  have hn : (N : ℝ) + 1 ≠ 0 := by positivity
  have hscale : Real.sqrt 2 * d.toReal = -((N : ℝ) + 1) * m.toReal := by
    have he := congrArg (fun x : ℝ => x * ((N : ℝ) + 1)) h
    have hcancel := div_mul_cancel₀ (Real.sqrt 2) hn
    have hp := congrArg (fun x : ℝ => x * d.toReal) hcancel
    nlinarith [he, hp]
  have he : Real.sqrt 2 = -((N : ℝ) + 1) * ((A : ℝ) + (B : ℝ) * Real.sqrt 5) / D := by
    apply (eq_div_iff hD).mpr
    rw [← hnorm, ← hm]
    calc
      Real.sqrt 2 * (d.toReal * dc) = (Real.sqrt 2 * d.toReal) * dc := by ring
      _ = -((N : ℝ) + 1) * (m.toReal * dc) := by rw [hscale]; ring
  apply sqrt_two_not_in_qsqrt_five
    (-((N : ℚ) + 1) * A / D) (-((N : ℚ) + 1) * B / D)
  push_cast
  rw [he]
  ring

theorem exists_small_constructive_push (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : Nat, 0 < Real.sqrt 2 / (N + 1) ∧ Real.sqrt 2 / (N + 1) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt 2 / δ)
  refine ⟨N, by positivity, ?_⟩
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)).mpr
  have hn := (div_lt_iff₀ hδ).mp hN
  nlinarith

theorem constructive_push_facets_nonsingular (N : Nat) (n shift : Grid5) :
    ∀ v ∈ realMargins n shift (Real.sqrt 2 / (N + 1)), v ≠ 0 := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.mp hp
  have hd := tieDirection_transverse f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact constructive_push_margin_ne_zero N _ _ hd
  · apply constructive_push_margin_ne_zero N
    simp only [QuadraticInt.neg]
    rcases hd with hd | hd
    · exact Or.inl (neg_ne_zero.mpr hd)
    · exact Or.inr (neg_ne_zero.mpr hd)

end Tessella.Exact.PenroseWindow
