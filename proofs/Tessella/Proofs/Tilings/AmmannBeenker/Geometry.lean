module

public import Tessella.Proofs.Tilings.AmmannBeenker.Tie
import Mathlib.Tactic.FinCases

/-! The strip window is the hidden projection of the open four-dimensional cube. -/

public section

namespace Tessella.Exact.AmmannBeenkerWindow

/-- The strict octagonal window in hidden-space coordinates. -/
@[expose] def strictWindow (c x y : ℝ) : Prop :=
  (-1 < y ∧ y < 2 * c) ∧ (-1 < x + y ∧ x + y < 1 + 2 * c) ∧
  (-c < x ∧ x < 1 + c) ∧ (-2 * c < x - y ∧ x - y < 2)

/-- Hidden-space coordinates of a shifted lattice point. -/
@[expose] noncomputable def hiddenX (n shift : Zeta8) : ℝ :=
  let m := shifted n shift
  ((m.c0 : ℝ) - Real.sqrt 2 / 2 * m.c1 + Real.sqrt 2 / 2 * m.c3) / 10000

@[expose] noncomputable def hiddenY (n shift : Zeta8) : ℝ :=
  let m := shifted n shift
  (Real.sqrt 2 / 2 * m.c1 - m.c2 + Real.sqrt 2 / 2 * m.c3) / 10000

private theorem realMargins_eq_margins (n shift : Zeta8) :
    realMargins (shifted n shift).c0 (shifted n shift).c1
      (shifted n shift).c2 (shifted n shift).c3 =
    (margins n shift).map (fun m => (m.a : ℝ) + m.b * Real.sqrt 2) := by
  simp [realMargins, margins]

private theorem margins_strips (m0 m1 m2 m3 : ℝ) :
    (∀ v ∈ realMargins m0 m1 m2 m3, 0 < v) ↔
      let c := Real.sqrt 2 / 2
      let x := (m0 - c * m1 + c * m3) / 10000
      let y := (c * m1 - m2 + c * m3) / 10000
      ((-1 < y ∧ y < 2 * c) ∧ (-1 < x + y ∧ x + y < 1 + 2 * c) ∧
        (-c < x ∧ x < 1 + c) ∧ (-2 * c < x - y ∧ x - y < 2)) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  have hs0 := congrArg (fun z : ℝ => z * m0) hs
  have hs1 := congrArg (fun z : ℝ => z * m1) hs
  have hs2 := congrArg (fun z : ℝ => z * m2) hs
  have hs3 := congrArg (fun z : ℝ => z * m3) hs
  simp only [realMargins, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · intro h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have h2' := mul_pos hp h2
    have h3' := mul_pos hp h3
    have h6' := mul_pos hp h6
    have h7' := mul_pos hp h7
    repeat' constructor
    · nlinarith only [h0]
    · nlinarith only [h1]
    · nlinarith only [h3', hs, hs0, hs2]
    · nlinarith only [h2', hs, hs0, hs2]
    · nlinarith only [h4]
    · nlinarith only [h5]
    · nlinarith only [h7', hs, hs0, hs2]
    · nlinarith only [h6', hs, hs0, hs2]
  · intro h
    have h0 := h.1.1
    have h1 := h.1.2
    have h2 := h.2.1.1
    have h3 := h.2.1.2
    have h4 := h.2.2.1.1
    have h5 := h.2.2.1.2
    have h6 := h.2.2.2.1
    have h7 := h.2.2.2.2
    have h2' := mul_pos hp (by linarith : 0 < (m0 - Real.sqrt 2 / 2 * m1 +
      Real.sqrt 2 / 2 * m3) / 10000 + (Real.sqrt 2 / 2 * m1 - m2 +
      Real.sqrt 2 / 2 * m3) / 10000 + 1)
    have h3' := mul_pos hp (by linarith : 0 < 1 + 2 * (Real.sqrt 2 / 2) -
      ((m0 - Real.sqrt 2 / 2 * m1 + Real.sqrt 2 / 2 * m3) / 10000 +
      (Real.sqrt 2 / 2 * m1 - m2 + Real.sqrt 2 / 2 * m3) / 10000))
    have h6' := mul_pos hp (by linarith : 0 < (m0 - Real.sqrt 2 / 2 * m1 +
      Real.sqrt 2 / 2 * m3) / 10000 - (Real.sqrt 2 / 2 * m1 - m2 +
      Real.sqrt 2 / 2 * m3) / 10000 + 2 * (Real.sqrt 2 / 2))
    have h7' := mul_pos hp (by linarith : 0 < 2 -
      ((m0 - Real.sqrt 2 / 2 * m1 + Real.sqrt 2 / 2 * m3) / 10000 -
      (Real.sqrt 2 / 2 * m1 - m2 + Real.sqrt 2 / 2 * m3) / 10000))
    repeat' constructor
    · nlinarith only [h0]
    · nlinarith only [h1]
    · nlinarith only [h3', hs, hs1, hs3]
    · nlinarith only [h2', hs, hs1, hs3]
    · nlinarith only [h4]
    · nlinarith only [h5]
    · nlinarith only [h7', hs, hs1, hs3]
    · nlinarith only [h6', hs, hs1, hs3]

/-- Strict real margins are equivalent to membership in the open window. -/
theorem realMargins_iff_strictWindow (m0 m1 m2 m3 : ℝ) :
    (∀ v ∈ realMargins m0 m1 m2 m3, 0 < v) ↔
     strictWindow (Real.sqrt 2 / 2)
       ((m0 - (Real.sqrt 2 / 2) * m1 + (Real.sqrt 2 / 2) * m3) / 10000)
       (((Real.sqrt 2 / 2) * m1 - m2 + (Real.sqrt 2 / 2) * m3) / 10000) := by
  simpa only [strictWindow] using margins_strips m0 m1 m2 m3

/-- Away from boundary ties, exact acceptance is the strict octagonal
window in the hidden plane. -/
theorem accepted_iff_strictWindow (n shift : Zeta8)
    (hn : ∀ m ∈ margins n shift, (m.a : ℝ) + m.b * Real.sqrt 2 ≠ 0) :
    accepted n shift = true ↔ strictWindow (Real.sqrt 2 / 2) (hiddenX n shift) (hiddenY n shift) := by
  rw [accepted_iff_strict_margins n shift hn, ← List.forall_mem_map,
    ← realMargins_eq_margins n shift, margins_strips]
  rfl

private theorem zonotope_iff (c x y : ℝ) (hc : 0 < c) :
    ((-1 < y ∧ y < 2 * c) ∧ (-1 < x + y ∧ x + y < 1 + 2 * c) ∧
      (-c < x ∧ x < 1 + c) ∧ (-2 * c < x - y ∧ x - y < 2)) ↔
    ∃ t0 t1 t2 t3 : ℝ, 0 < t0 ∧ t0 < 1 ∧ 0 < t1 ∧ t1 < 1 ∧
      0 < t2 ∧ t2 < 1 ∧ 0 < t3 ∧ t3 < 1 ∧
      x = t0 - c * t1 + c * t3 ∧ y = c * t1 - t2 + c * t3 := by
  constructor
  · intro h
    let lo := max (max (max 0 (-x)) (y - c)) ((y - x) / 2)
    let hi := min (min (min c (y + 1)) (1 + c - x)) ((y + 2 - x) / 2)
    have hgap : lo < hi := by
      dsimp [lo, hi]
      simp only [max_lt_iff, lt_min_iff]
      repeat' constructor
      all_goals linarith [h.1.1, h.1.2, h.2.1.1, h.2.1.2,
        h.2.2.1.1, h.2.2.1.2, h.2.2.2.1, h.2.2.2.2]
    let u := (lo + hi) / 2
    have hulo : lo < u := by dsimp [u]; linarith
    have huhi : u < hi := by dsimp [u]; linarith
    have hl := hulo
    have hh := huhi
    dsimp [lo] at hl
    dsimp [hi] at hh
    simp only [max_lt_iff] at hl
    simp only [lt_min_iff] at hh
    let vlo := max (max 0 (x + u - 1)) (y - u)
    let vhi := min (min c (x + u)) (y + 1 - u)
    have hvgap : vlo < vhi := by
      dsimp [vlo, vhi]
      simp only [max_lt_iff, lt_min_iff]
      repeat' constructor
      all_goals linarith [hl.1.1.1, hl.1.1.2, hl.1.2, hl.2,
        hh.1.1.1, hh.1.1.2, hh.1.2, hh.2]
    let v := (vlo + vhi) / 2
    have hvlo : vlo < v := by dsimp [v]; linarith
    have hvhi : v < vhi := by dsimp [v]; linarith
    have hvL := hvlo
    have hvH := hvhi
    dsimp [vlo] at hvL
    dsimp [vhi] at hvH
    simp only [max_lt_iff] at hvL
    simp only [lt_min_iff] at hvH
    refine ⟨x + u - v, u / c, u + v - y, v / c, ?_⟩
    have hu0 : 0 < u := hl.1.1.1
    have huc : u < c := hh.1.1.1
    have hv0 : 0 < v := hvL.1.1
    have hvc : v < c := hvH.1.1
    have hcne : c ≠ 0 := ne_of_gt hc
    have hcu : c * (u / c) = u := by field_simp
    have hcv : c * (v / c) = v := by field_simp
    refine ⟨?_, ?_, div_pos hu0 hc, (div_lt_one hc).mpr huc, ?_, ?_,
      div_pos hv0 hc, (div_lt_one hc).mpr hvc, ?_, ?_⟩ <;> linarith
  · rintro ⟨t0, t1, t2, t3, ht0, ht0', ht1, ht1', ht2, ht2', ht3, ht3', rfl, rfl⟩
    have h1 := mul_pos hc ht1
    have h1' : c * t1 < c := by nlinarith
    have h3 := mul_pos hc ht3
    have h3' : c * t3 < c := by nlinarith
    repeat' constructor
    all_goals linarith

/-- Page and hidden projections form orthogonal complementary planes, with
the common scale factor two in their combined dot product. -/
theorem projection_dot_identity (u0 u1 u2 u3 v0 v1 v2 v3 : ℝ) :
    let c := Real.sqrt 2 / 2
    (u0 + c * u1 - c * u3) * (v0 + c * v1 - c * v3) +
      (c * u1 + u2 + c * u3) * (c * v1 + v2 + c * v3) +
      (u0 - c * u1 + c * u3) * (v0 - c * v1 + c * v3) +
      (c * u1 - u2 + c * u3) * (c * v1 - v2 + c * v3) =
        2 * (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 := congrArg (fun z : ℝ => z * u1 * v1) hs
  have hs3 := congrArg (fun z : ℝ => z * u3 * v3) hs
  dsimp only
  nlinarith only [hs1, hs3]

/-- Integer separation makes the coordinate products nonnegative when the
two face-coordinate differences have the same sign. -/
theorem coordinate_separation_nonneg (m : ℤ) (a b : ℝ)
    (ha : -1 < a ∧ a < 1) (hb : -1 < b ∧ b < 1) (hab : 0 ≤ a * b) :
    0 ≤ ((m : ℝ) - a) * ((m : ℝ) - b) := by
  by_cases hm : m = 0
  · simpa [hm] using hab
  · by_cases hp : 0 < m
    · have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hp
      exact mul_nonneg (by linarith) (by linarith)
    · have hmr : (m : ℝ) ≤ -1 := by
        have : m ≤ -1 := by omega
        exact_mod_cast this
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- Complementary page and hidden coordinates give a nonnegative product.
Zero product forces the integer separation and cross terms to vanish. -/
theorem complementary_coordinate_separation (m : ℤ) (a b c d : ℝ)
    (ha : 0 ≤ a ∧ a < 1) (hb : 0 ≤ b ∧ b < 1)
    (hc : 0 ≤ c ∧ c < 1) (hd : 0 ≤ d ∧ d < 1)
    (hac : a * c = 0) (hbd : b * d = 0) :
    0 ≤ ((m : ℝ) + a - b) * ((m : ℝ) - c + d) ∧
      (((m : ℝ) + a - b) * ((m : ℝ) - c + d) = 0 →
        m = 0 ∧ a * d = 0 ∧ b * c = 0) := by
  have had := mul_nonneg ha.1 hd.1
  have hbc := mul_nonneg hb.1 hc.1
  by_cases hm : m = 0
  · subst m
    push_cast
    constructor
    · nlinarith
    · intro he
      refine ⟨trivial, ?_, ?_⟩ <;> nlinarith
  · by_cases hp : 0 < m
    · have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hp
      have hpos : 0 < ((m : ℝ) + a - b) * ((m : ℝ) - c + d) :=
        mul_pos (by linarith) (by linarith)
      exact ⟨hpos.le, fun hz => (ne_of_gt hpos hz).elim⟩
    · have hmr : (m : ℝ) ≤ -1 := by
        have : m ≤ -1 := by omega
        exact_mod_cast this
      have hpos : 0 < ((m : ℝ) + a - b) * ((m : ℝ) - c + d) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      exact ⟨hpos.le, fun hz => (ne_of_gt hpos hz).elim⟩

/-- If page and hidden projections coincide for two complementary cube faces
with interior coordinates, their integer bases coincide and the cross terms
of their face coordinates vanish. -/
theorem complementary_faces_separated (m : Fin 4 → ℤ) (a b c d : Fin 4 → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i < 1) (hb : ∀ i, 0 ≤ b i ∧ b i < 1)
    (hc : ∀ i, 0 ≤ c i ∧ c i < 1) (hd : ∀ i, 0 ≤ d i ∧ d i < 1)
    (hac : ∀ i, a i * c i = 0) (hbd : ∀ i, b i * d i = 0)
    (hx : let r := Real.sqrt 2 / 2
      let p := fun i => (m i : ℝ) + a i - b i
      p 0 + r * p 1 - r * p 3 = 0)
    (hy : let r := Real.sqrt 2 / 2
      let p := fun i => (m i : ℝ) + a i - b i
      r * p 1 + p 2 + r * p 3 = 0)
    (hu : let r := Real.sqrt 2 / 2
      let q := fun i => (m i : ℝ) - c i + d i
      q 0 - r * q 1 + r * q 3 = 0)
    (hv : let r := Real.sqrt 2 / 2
      let q := fun i => (m i : ℝ) - c i + d i
      r * q 1 - q 2 + r * q 3 = 0) :
    ∀ i, m i = 0 ∧ a i * d i = 0 ∧ b i * c i = 0 := by
  let p := fun i => (m i : ℝ) + a i - b i
  let q := fun i => (m i : ℝ) - c i + d i
  have hdot := projection_dot_identity (p 0) (p 1) (p 2) (p 3) (q 0) (q 1) (q 2) (q 3)
  change p 0 + Real.sqrt 2 / 2 * p 1 - Real.sqrt 2 / 2 * p 3 = 0 at hx
  change Real.sqrt 2 / 2 * p 1 + p 2 + Real.sqrt 2 / 2 * p 3 = 0 at hy
  change q 0 - Real.sqrt 2 / 2 * q 1 + Real.sqrt 2 / 2 * q 3 = 0 at hu
  change Real.sqrt 2 / 2 * q 1 - q 2 + Real.sqrt 2 / 2 * q 3 = 0 at hv
  dsimp only at hdot
  rw [hx, hy, hu, hv] at hdot
  have hs : p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 = 0 := by linarith
  have hh : ∀ i, 0 ≤ p i * q i ∧ (p i * q i = 0 →
      m i = 0 ∧ a i * d i = 0 ∧ b i * c i = 0) := by
    intro i
    exact complementary_coordinate_separation (m i) (a i) (b i) (c i) (d i)
      (ha i) (hb i) (hc i) (hd i) (hac i) (hbd i)
  intro i
  apply (hh i).2
  have h0 := (hh 0).1
  have h1 := (hh 1).1
  have h2 := (hh 2).1
  have h3 := (hh 3).1
  have hz0 : p 0 * q 0 = 0 := by linarith
  have hz1 : p 1 * q 1 = 0 := by linarith
  have hz2 : p 2 * q 2 = 0 := by linarith
  have hz3 : p 3 * q 3 = 0 := by linarith
  fin_cases i
  · exact hz0
  · exact hz1
  · exact hz2
  · exact hz3

/-- The padding used for a viewport query is conservative in exact arithmetic
when the base is within two unit edges of the viewport and its hidden
coordinate lies in the window's bounding interval. -/
theorem real_viewport_padding (lo hi x shift hidden a : ℝ)
    (hx : lo - 2 ≤ x ∧ x ≤ hi + 2) (hh : -2 ≤ hidden ∧ hidden ≤ 2)
    (ha : a = (x + shift - hidden) * (Real.sqrt 2 / 2)) :
    (lo + shift) * (Real.sqrt 2 / 2) - 4 < a ∧
      a < (hi + shift) * (Real.sqrt 2 / 2) + 4 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  have hu : Real.sqrt 2 < 2 := by nlinarith
  have hl := mul_nonneg hp.le (by linarith : 0 ≤ x - lo - hidden + 4)
  have hr := mul_nonneg hp.le (by linarith : 0 ≤ hi - x + hidden + 4)
  constructor <;> nlinarith

/-- The accepted base's two search coordinates lie in the padded real
viewport query whenever the page projection is within two unit edges.
This statement does not model rounding in the executable Float query. -/
theorem accepted_base_real_viewport (n shift : Zeta8) (loX loY hiX hiY : ℝ)
    (ha : accepted n shift = true)
    (hx : let c := Real.sqrt 2 / 2
      let x := (n.c0 : ℝ) + c * ((n.c1 : ℝ) - n.c3)
      loX - 2 ≤ x ∧ x ≤ hiX + 2)
    (hy : let c := Real.sqrt 2 / 2
      let y := (n.c2 : ℝ) + c * ((n.c1 : ℝ) + n.c3)
      loY - 2 ≤ y ∧ y ≤ hiY + 2) :
    let c := Real.sqrt 2 / 2
    let sx := ((shift.c0 : ℝ) - c * ((shift.c1 : ℝ) - shift.c3)) / 10000
    let sy := ((shift.c2 : ℝ) - c * ((shift.c1 : ℝ) + shift.c3)) / 10000
    (loX + sx) * c - 4 < (n.c1 : ℝ) - n.c3 ∧
      (n.c1 : ℝ) - n.c3 < (hiX + sx) * c + 4 ∧
      (loY + sy) * c - 4 < (n.c1 : ℝ) + n.c3 ∧
      (n.c1 : ℝ) + n.c3 < (hiY + sy) * c + 4 := by
  let c := Real.sqrt 2 / 2
  let x := (n.c0 : ℝ) + c * ((n.c1 : ℝ) - n.c3)
  let y := (n.c2 : ℝ) + c * ((n.c1 : ℝ) + n.c3)
  let sx := ((shift.c0 : ℝ) - c * ((shift.c1 : ℝ) - shift.c3)) / 10000
  let sy := ((shift.c2 : ℝ) - c * ((shift.c1 : ℝ) + shift.c3)) / 10000
  let m := shifted n shift
  let hx' := ((m.c0 : ℝ) + c * ((m.c3 : ℝ) - m.c1)) / 10000
  let hy' := ((m.c2 : ℝ) - c * ((m.c1 : ℝ) + m.c3)) / 10000
  have hb := accepted_hidden_bounds n shift ha
  dsimp only at hb
  have hhx : -2 ≤ hx' ∧ hx' ≤ 2 := by
    dsimp [hx', c, m]
    constructor <;> linarith [hb.1, hb.2.1]
  have hhy : -2 ≤ hy' ∧ hy' ≤ 2 := by
    dsimp [hy', c, m]
    constructor <;> linarith [hb.2.2.1, hb.2.2.2]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc : 2 * c * c = 1 := by dsimp [c]; nlinarith
  have hd : (n.c1 : ℝ) - n.c3 = (x + sx - hx') * c := by
    dsimp [x, sx, hx', m, shifted, Zeta8.add, Zeta8.scale]
    push_cast
    ring_nf
    nlinarith [congrArg (fun z : ℝ => z * ((n.c1 : ℝ) - n.c3)) hc]
  have he : (n.c1 : ℝ) + n.c3 = (y + sy - hy') * c := by
    dsimp [y, sy, hy', m, shifted, Zeta8.add, Zeta8.scale]
    push_cast
    ring_nf
    nlinarith [congrArg (fun z : ℝ => z * ((n.c1 : ℝ) + n.c3)) hc]
  exact ⟨(real_viewport_padding loX hiX x sx hx' _ hx hhx hd).1,
    (real_viewport_padding loX hiX x sx hx' _ hx hhx hd).2,
    (real_viewport_padding loY hiY y sy hy' _ hy hhy he).1,
    (real_viewport_padding loY hiY y sy hy' _ hy hhy he).2⟩

/-- For a nonsingular lattice point, acceptance is exactly membership in the
hidden projection of the open unit four-cube. -/
theorem accepted_iff_mem_interior (n shift : Zeta8)
    (hn : ∀ m ∈ margins n shift, (m.a : ℝ) + m.b * Real.sqrt 2 ≠ 0) :
    let m := shifted n shift
    let c := Real.sqrt 2 / 2
    let x := ((m.c0 : ℝ) - c * m.c1 + c * m.c3) / 10000
    let y := (c * m.c1 - m.c2 + c * m.c3) / 10000
    accepted n shift = true ↔
      ∃ t0 t1 t2 t3 : ℝ, 0 < t0 ∧ t0 < 1 ∧ 0 < t1 ∧ t1 < 1 ∧
        0 < t2 ∧ t2 < 1 ∧ 0 < t3 ∧ t3 < 1 ∧
        x = t0 - c * t1 + c * t3 ∧ y = c * t1 - t2 + c * t3 := by
  rw [accepted_iff_strict_margins n shift hn, ← List.forall_mem_map,
    ← realMargins_eq_margins n shift, margins_strips]
  exact zonotope_iff _ _ _ (by positivity)

end Tessella.Exact.AmmannBeenkerWindow
