module

public import Tessella.Proofs.Tilings.AmmannBeenker.Geometry
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-! Complementary domains for the six projected four-dimensional faces. -/

public section

namespace Tessella.Exact.AmmannBeenkerWindow

/-- Hidden projections of the four lattice basis vectors. -/
@[expose] noncomputable def hiddenDirection (k : ℕ) : ℝ × ℝ :=
  let c := Real.sqrt 2 / 2
  match k with
  | 0 => (1, 0)
  | 1 => (-c, c)
  | 2 => (0, -1)
  | _ => (c, c)

theorem hidden_add_step (n shift : Zeta8) (k : ℕ) (hk : k < 4) :
    hiddenX (n + step k) shift = hiddenX n shift + (hiddenDirection k).1 ∧
      hiddenY (n + step k) shift = hiddenY n shift + (hiddenDirection k).2 := by
  change hiddenX (Zeta8.add n (step k)) shift = hiddenX n shift + (hiddenDirection k).1 ∧
    hiddenY (Zeta8.add n (step k)) shift = hiddenY n shift + (hiddenDirection k).2
  interval_cases k <;>
    simp [hiddenX, hiddenY, hiddenDirection, shifted, step, Zeta8.add, Zeta8.scale] <;>
    (try constructor) <;> ring

theorem face01_strips (c x y : ℝ) (_hc : 0 < c) (hc1 : c < 1) :
    (strictWindow c x y ∧ strictWindow c (x + 1) y ∧
      strictWindow c (x - c) (y + c) ∧ strictWindow c (x + 1 - c) (y + c)) ↔
      (0 < x ∧ x < c ∧ 0 < x - y ∧ x - y < 1) := by
  constructor
  · intro h
    have h0 := h.2.2.1.2.2.1.1
    have h1 := h.2.1.2.2.1.2
    have h2 := h.2.2.1.2.2.2.1
    have h3 := h.2.1.2.2.2.2
    dsimp [strictWindow] at *
    repeat' constructor
    all_goals linarith
  · intro h
    simp only [strictWindow]
    repeat' constructor
    all_goals linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem face02_strips (c x y : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    (strictWindow c x y ∧ strictWindow c (x + 1) y ∧ strictWindow c x (y - 1) ∧
      strictWindow c (x + 1) (y - 1)) ↔
      (0 < x + y ∧ x + y < 2 * c ∧ 0 < y - x ∧ y - x < 2 * c) := by
  constructor
  · intro h
    have h0 := h.2.2.1.2.1.1
    have h1 := h.2.1.2.1.2
    have h2 := h.2.2.2.2.2.2.2
    have h3 := h.1.2.2.2.1
    dsimp [strictWindow] at *
    repeat' constructor
    all_goals linarith
  · intro h
    simp only [strictWindow]
    repeat' constructor
    all_goals linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem face03_strips (c x y : ℝ) (_hc : 0 < c) (hc1 : c < 1) :
    (strictWindow c x y ∧ strictWindow c (x + 1) y ∧ strictWindow c (x + c) (y + c) ∧
      strictWindow c (x + 1 + c) (y + c)) ↔
      (-c < x ∧ x < 0 ∧ 0 < -x - y ∧ -x - y < 1) := by
  constructor
  · intro h
    have h0 := h.1.2.2.1.1
    have h1 := h.2.2.2.2.2.1.2
    have h2 := h.2.2.2.2.1.2
    have h3 := h.1.2.1.1
    dsimp [strictWindow] at *
    repeat' constructor
    all_goals linarith
  · intro h
    simp only [strictWindow]
    repeat' constructor
    all_goals linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem face12_strips (c x y : ℝ) (_hc : 0 < c) (hc1 : c < 1) :
    (strictWindow c x y ∧ strictWindow c (x - c) (y + c) ∧ strictWindow c x (y - 1) ∧
      strictWindow c (x - c) (y + c - 1)) ↔
      (0 < y ∧ y < c ∧ 0 < x - y ∧ x - y < 1) := by
  constructor
  · intro h
    have h0 := h.2.2.1.1.1
    have h1 := h.2.1.1.2
    have h2 := h.2.1.2.2.2.1
    have h3 := h.2.2.1.2.2.2.2
    dsimp [strictWindow] at *
    repeat' constructor
    all_goals linarith
  · intro h
    simp only [strictWindow]
    repeat' constructor
    all_goals linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem face13_strips (c x y : ℝ) (hc : 0 < c) (_hc1 : c < 1) :
    (strictWindow c x y ∧ strictWindow c (x - c) (y + c) ∧ strictWindow c (x + c) (y + c) ∧
      strictWindow c x (y + 2 * c)) ↔
      (0 < x ∧ x < 1 ∧ -1 < y ∧ y < 0) := by
  constructor
  · intro h
    have h0 := h.2.1.2.2.1.1
    have h1 := h.2.2.1.2.2.1.2
    have h2 := h.1.1.1
    have h3 := h.2.2.2.1.2
    dsimp [strictWindow] at *
    repeat' constructor
    all_goals linarith
  · intro h
    simp only [strictWindow]
    repeat' constructor
    all_goals linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem face23_strips (c x y : ℝ) (_hc : 0 < c) (hc1 : c < 1) :
    (strictWindow c x y ∧ strictWindow c x (y - 1) ∧ strictWindow c (x + c) (y + c) ∧
      strictWindow c (x + c) (y - 1 + c)) ↔
      (0 < y ∧ y < c ∧ 0 < x + y ∧ x + y < 1) := by
  constructor
  · intro h
    have h0 := h.2.1.1.1
    have h1 := h.2.2.1.1.2
    have h2 := h.2.1.2.1.1
    have h3 := h.2.2.1.2.1.2
    dsimp [strictWindow] at *
    repeat' constructor
    all_goals linarith
  · intro h
    simp only [strictWindow]
    repeat' constructor
    all_goals linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- Strict complementary face domains in hidden-space coordinates. -/
@[expose] def faceDomain (c : ℝ) (k l : ℕ) (x y : ℝ) : Prop :=
  match k, l with
  | 0, 1 => 0 < x ∧ x < c ∧ 0 < x - y ∧ x - y < 1
  | 0, 2 => 0 < x + y ∧ x + y < 2 * c ∧ 0 < y - x ∧ y - x < 2 * c
  | 0, 3 => -c < x ∧ x < 0 ∧ 0 < -x - y ∧ -x - y < 1
  | 1, 2 => 0 < y ∧ y < c ∧ 0 < x - y ∧ x - y < 1
  | 1, 3 => 0 < x ∧ x < 1 ∧ -1 < y ∧ y < 0
  | 2, 3 => 0 < y ∧ y < c ∧ 0 < x + y ∧ x + y < 1
  | _, _ => False

/-- Four strict window tests are equivalent to the complementary face domain. -/
theorem four_strictWindow_iff_domain (k l : ℕ) (hk : k < l) (hl : l < 4)
    (x y : ℝ) :
    (strictWindow (Real.sqrt 2 / 2) x y ∧
      strictWindow (Real.sqrt 2 / 2) (x + (hiddenDirection k).1) (y + (hiddenDirection k).2) ∧
      strictWindow (Real.sqrt 2 / 2) (x + (hiddenDirection l).1) (y + (hiddenDirection l).2) ∧
      strictWindow (Real.sqrt 2 / 2) (x + (hiddenDirection k).1 + (hiddenDirection l).1)
        (y + (hiddenDirection k).2 + (hiddenDirection l).2)) ↔
      faceDomain (Real.sqrt 2 / 2) k l x y := by
  have hk4 : k < 4 := by omega
  have hc : 0 < Real.sqrt 2 / 2 := by positivity
  have hc1 : Real.sqrt 2 / 2 < 1 := by
    have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hp : 0 < Real.sqrt 2 := by positivity
    nlinarith
  interval_cases k <;> interval_cases l <;>
    simp_all only [faceDomain, hiddenDirection]
  all_goals first
    | simpa only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, and_assoc, two_mul,
        zero_add, add_zero, add_neg_cancel, neg_add_cancel,
        add_neg_cancel_left, neg_add_cancel_left] using
        face01_strips _ x y hc hc1
    | simpa only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, and_assoc, two_mul,
        zero_add, add_zero, add_neg_cancel, neg_add_cancel,
        add_neg_cancel_left, neg_add_cancel_left] using
        face02_strips _ x y hc hc1
    | simpa only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, and_assoc, two_mul,
        zero_add, add_zero, add_neg_cancel, neg_add_cancel,
        add_neg_cancel_left, neg_add_cancel_left] using
        face03_strips _ x y hc hc1
    | simpa only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, and_assoc, two_mul,
        zero_add, add_zero, add_neg_cancel, neg_add_cancel,
        add_neg_cancel_left, neg_add_cancel_left] using
        face12_strips _ x y hc hc1
    | simpa only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, and_assoc, two_mul,
        zero_add, add_zero, add_neg_cancel, neg_add_cancel,
        add_neg_cancel_left, neg_add_cancel_left] using
        face13_strips _ x y hc hc1
    | simpa only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, and_assoc, two_mul,
        zero_add, add_zero, add_neg_cancel, neg_add_cancel,
        add_neg_cancel_left, neg_add_cancel_left] using
        face23_strips _ x y hc hc1

/-- For a nonsingular shift, the executable four-corner face predicate is
exactly the appropriate complementary domain in the hidden plane. -/
theorem faceAccepted_iff_domain (base shift : Zeta8) (k l : ℕ)
    (hk : k < l) (hl : l < 4)
    (hn : ∀ n m, m ∈ margins n shift → (m.a : ℝ) + m.b * Real.sqrt 2 ≠ 0) :
    faceAccepted base shift k l = true ↔
      faceDomain (Real.sqrt 2 / 2) k l (hiddenX base shift) (hiddenY base shift) := by
  have hk4 : k < 4 := by omega
  have h0 := accepted_iff_strictWindow base shift (hn base)
  have h1 := accepted_iff_strictWindow (base + step k) shift (hn (base + step k))
  have h2 := accepted_iff_strictWindow (base + step l) shift (hn (base + step l))
  have h3 := accepted_iff_strictWindow (base + step k + step l) shift
    (hn (base + step k + step l))
  have hstepK := hidden_add_step base shift k hk4
  have hstepL := hidden_add_step base shift l hl
  have hstepKL := hidden_add_step (base + step k) shift l hl
  rw [hstepK.1, hstepK.2] at h1 hstepKL
  rw [hstepL.1, hstepL.2] at h2
  rw [hstepKL.1, hstepKL.2] at h3
  simp only [faceAccepted, Bool.and_eq_true, h0, h1, h2, h3]
  simpa only [and_assoc] using
    four_strictWindow_iff_domain k l hk hl (hiddenX base shift) (hiddenY base shift)

/-- Coordinates on the two generators complementary to a lattice face. -/
@[expose] def complementaryCoordinates (k l : ℕ) (t : Fin 4 → ℝ) : Prop :=
  ∀ i, if i.val = k ∨ i.val = l then t i = 0 else 0 < t i ∧ t i < 1

/-- Every strict face-domain point has interior coordinates on the two
complementary hidden generators. -/
theorem faceDomain_coordinates (k l : ℕ) (hk : k < l) (hl : l < 4)
    (x y : ℝ) (h : faceDomain (Real.sqrt 2 / 2) k l x y) :
    ∃ t : Fin 4 → ℝ, complementaryCoordinates k l t ∧
      x = t 0 - (Real.sqrt 2 / 2) * t 1 + (Real.sqrt 2 / 2) * t 3 ∧
      y = (Real.sqrt 2 / 2) * t 1 - t 2 + (Real.sqrt 2 / 2) * t 3 := by
  let c := Real.sqrt 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : 0 < 2 * c := by positivity
  have hcne : c ≠ 0 := ne_of_gt hc
  have hc2ne : 2 * c ≠ 0 := ne_of_gt hc2
  change faceDomain c k l x y at h
  change ∃ t : Fin 4 → ℝ, complementaryCoordinates k l t ∧
    x = t 0 - c * t 1 + c * t 3 ∧ y = c * t 1 - t 2 + c * t 3
  have hk4 : k < 4 := by omega
  interval_cases k <;> interval_cases l <;> simp only [faceDomain] at h
  · refine ⟨![0, 0, x - y, x / c], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [h.2.2.1, h.2.2.2, div_pos h.1 hc,
        (div_lt_one hc).mpr h.2.1]
    · simp
      field_simp
    · simp
      have : c * (x / c) = x := by field_simp
      linarith
  · refine ⟨![0, (y - x) / (2 * c), 0, (x + y) / (2 * c)], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [div_pos h.2.2.1 hc2,
        (div_lt_one hc2).mpr h.2.2.2, div_pos h.1 hc2,
        (div_lt_one hc2).mpr h.2.1]
    · simp
      field_simp
      ring
    · simp
      field_simp
      ring
  · refine ⟨![0, -x / c, -x - y, 0], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [div_pos (by linarith : 0 < -x) hc,
        (div_lt_one hc).mpr (by linarith : -x < c), h.2.2.1, h.2.2.2]
    · simp
      field_simp
    · simp
      have : c * (-x / c) = -x := by field_simp
      linarith
  · refine ⟨![x - y, 0, 0, y / c], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [h.2.2.1, h.2.2.2,
        div_pos h.1 hc, (div_lt_one hc).mpr h.2.1]
    · simp
      have : c * (y / c) = y := by field_simp
      linarith
    · simp
      field_simp
  · refine ⟨![x, 0, -y, 0], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [h.1, h.2.1, h.2.2.2]
      linarith [h.2.2.1]
    · simp
    · simp
  · refine ⟨![x + y, y / c, 0, 0], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [h.2.2.1, h.2.2.2,
        div_pos h.1 hc, (div_lt_one hc).mpr h.2.1]
    · simp
      have : c * (y / c) = y := by field_simp
      linarith
    · simp
      field_simp

/-- The strict complementary domain is exactly the open parallelogram of
the two hidden generators outside the page face. -/
theorem faceDomain_iff_coordinates (k l : ℕ) (hk : k < l) (hl : l < 4)
    (x y : ℝ) :
    faceDomain (Real.sqrt 2 / 2) k l x y ↔
      ∃ t : Fin 4 → ℝ, complementaryCoordinates k l t ∧
        x = t 0 - (Real.sqrt 2 / 2) * t 1 + (Real.sqrt 2 / 2) * t 3 ∧
        y = (Real.sqrt 2 / 2) * t 1 - t 2 + (Real.sqrt 2 / 2) * t 3 := by
  constructor
  · exact faceDomain_coordinates k l hk hl x y
  · rintro ⟨t, ht, hx, hy⟩
    let c := Real.sqrt 2 / 2
    have hc : 0 < c := by dsimp [c]; positivity
    have ht0 := ht 0
    have ht1 := ht 1
    have ht2 := ht 2
    have ht3 := ht 3
    change x = t 0 - c * t 1 + c * t 3 at hx
    change y = c * t 1 - t 2 + c * t 3 at hy
    change faceDomain c k l x y
    have hk4 : k < 4 := by omega
    interval_cases k <;> interval_cases l <;>
      norm_num at ht0 ht1 ht2 ht3
    all_goals simp only [faceDomain]
    all_goals try {
      have hpos1 : 0 < c * t 1 := mul_pos hc ht1.1
      have hlt1 : c * t 1 < c := by nlinarith
    }
    all_goals try {
      have hpos3 : 0 < c * t 3 := mul_pos hc ht3.1
      have hlt3 : c * t 3 < c := by nlinarith
    }
    all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- For a nonsingular shift, the executable face test is equivalent to an
open complementary-generator parallelogram in hidden space. -/
theorem faceAccepted_iff_complementary_coordinates (base shift : Zeta8) (k l : ℕ)
    (hk : k < l) (hl : l < 4)
    (hn : ∀ n m, m ∈ margins n shift → (m.a : ℝ) + m.b * Real.sqrt 2 ≠ 0) :
    faceAccepted base shift k l = true ↔
      ∃ t : Fin 4 → ℝ, complementaryCoordinates k l t ∧
        hiddenX base shift = t 0 - (Real.sqrt 2 / 2) * t 1 +
          (Real.sqrt 2 / 2) * t 3 ∧
        hiddenY base shift = (Real.sqrt 2 / 2) * t 1 - t 2 +
          (Real.sqrt 2 / 2) * t 3 := by
  exact (faceAccepted_iff_domain base shift k l hk hl hn).trans
    (faceDomain_iff_coordinates k l hk hl _ _)

/-- Lattice coordinates indexed by the four basis directions. -/
@[expose] def latticeCoordinates (n : Zeta8) : Fin 4 → ℤ :=
  ![n.c0, n.c1, n.c2, n.c3]

/-- Interior coordinates on the two generators of a page face. -/
@[expose] def pageFaceCoordinates (k l : ℕ) (a : Fin 4 → ℝ) : Prop :=
  ∀ i, if i.val = k ∨ i.val = l then 0 < a i ∧ a i < 1 else a i = 0

/-- The open page parallelogram of a lattice face. -/
@[expose] noncomputable def pageFaceInterior (n : Zeta8) (k l : ℕ) (x y : ℝ) : Prop :=
  ∃ a : Fin 4 → ℝ, pageFaceCoordinates k l a ∧
    x = (n.c0 : ℝ) + a 0 + (Real.sqrt 2 / 2) * ((n.c1 : ℝ) + a 1) -
      (Real.sqrt 2 / 2) * ((n.c3 : ℝ) + a 3) ∧
    y = (Real.sqrt 2 / 2) * ((n.c1 : ℝ) + a 1) + (n.c2 : ℝ) + a 2 +
      (Real.sqrt 2 / 2) * ((n.c3 : ℝ) + a 3)

/-- Faces whose hidden bases lie in complementary domains for a common real
offset cannot share a page-interior point unless they are the same face. -/
theorem faceDomains_interior_unique (n p shift : Zeta8) (u v : ℝ) (k l r s : ℕ)
    (hk : k < l) (hl : l < 4) (hr : r < s) (hs : s < 4)
    (hface : faceDomain (Real.sqrt 2 / 2) k l (hiddenX n shift + u) (hiddenY n shift + v))
    (hface' : faceDomain (Real.sqrt 2 / 2) r s (hiddenX p shift + u) (hiddenY p shift + v))
    (x y : ℝ) (hi : pageFaceInterior n k l x y) (hi' : pageFaceInterior p r s x y) :
    n = p ∧ k = r ∧ l = s := by
  obtain ⟨a, ha, hax, hay⟩ := hi
  obtain ⟨b, hb, hbx, hby⟩ := hi'
  obtain ⟨c, hc, hcx, hcy⟩ :=
    faceDomain_coordinates k l hk hl _ _ hface
  obtain ⟨d, hd, hdx, hdy⟩ :=
    faceDomain_coordinates r s hr hs _ _ hface'
  let m : Fin 4 → ℤ := fun i => latticeCoordinates n i - latticeCoordinates p i
  have ha' : ∀ i, 0 ≤ a i ∧ a i < 1 := by
    intro i
    have h := ha i
    split at h
    · exact ⟨h.1.le, h.2⟩
    · simp [h]
  have hb' : ∀ i, 0 ≤ b i ∧ b i < 1 := by
    intro i
    have h := hb i
    split at h
    · exact ⟨h.1.le, h.2⟩
    · simp [h]
  have hc' : ∀ i, 0 ≤ c i ∧ c i < 1 := by
    intro i
    have h := hc i
    split at h
    · simp [h]
    · exact ⟨h.1.le, h.2⟩
  have hd' : ∀ i, 0 ≤ d i ∧ d i < 1 := by
    intro i
    have h := hd i
    split at h
    · simp [h]
    · exact ⟨h.1.le, h.2⟩
  have hac : ∀ i, a i * c i = 0 := by
    intro i
    have h := ha i
    have h' := hc i
    split at h <;> simp_all
  have hbd : ∀ i, b i * d i = 0 := by
    intro i
    have h := hb i
    have h' := hd i
    split at h <;> simp_all
  have hpx : let t := fun i => (m i : ℝ) + a i - b i
      t 0 + (Real.sqrt 2 / 2) * t 1 - (Real.sqrt 2 / 2) * t 3 = 0 := by
    dsimp [m, latticeCoordinates]
    push_cast
    linarith
  have hpy : let t := fun i => (m i : ℝ) + a i - b i
      (Real.sqrt 2 / 2) * t 1 + t 2 + (Real.sqrt 2 / 2) * t 3 = 0 := by
    dsimp [m, latticeCoordinates]
    push_cast
    linarith
  have hux : let t := fun i => (m i : ℝ) - c i + d i
      t 0 - (Real.sqrt 2 / 2) * t 1 + (Real.sqrt 2 / 2) * t 3 = 0 := by
    dsimp [m, latticeCoordinates]
    push_cast
    simp [hiddenX, shifted, Zeta8.add, Zeta8.scale] at hcx hdx
    linarith
  have huy : let t := fun i => (m i : ℝ) - c i + d i
      (Real.sqrt 2 / 2) * t 1 - t 2 + (Real.sqrt 2 / 2) * t 3 = 0 := by
    dsimp [m, latticeCoordinates]
    push_cast
    simp [hiddenY, shifted, Zeta8.add, Zeta8.scale] at hcy hdy
    linarith
  have hsep := complementary_faces_separated m a b c d ha' hb' hc' hd' hac hbd hpx hpy hux huy
  have hbase : n = p := by
    have h0 := (hsep 0).1
    have h1 := (hsep 1).1
    have h2 := (hsep 2).1
    have h3 := (hsep 3).1
    dsimp [m, latticeCoordinates] at h0 h1 h2 h3
    have h0' := sub_eq_zero.mp h0
    have h1' := sub_eq_zero.mp h1
    have h2' := sub_eq_zero.mp h2
    have h3' := sub_eq_zero.mp h3
    cases n; cases p
    simp_all only
  have hsame : ∀ i : Fin 4, (i.val = k ∨ i.val = l) ↔ (i.val = r ∨ i.val = s) := by
    intro i
    constructor
    · intro h
      by_contra h'
      have haI := ha i
      have hdI := hd i
      simp [h] at haI
      simp [h'] at hdI
      have hzero := (hsep i).2.1
      exact (ne_of_gt (mul_pos haI.1 hdI.1)) hzero
    · intro h
      by_contra h'
      have hbI := hb i
      have hcI := hc i
      simp [h] at hbI
      simp [h'] at hcI
      have hzero := (hsep i).2.2
      exact (ne_of_gt (mul_pos hbI.1 hcI.1)) hzero
  have hk4 : k < 4 := by omega
  have hr4 : r < 4 := by omega
  have h0 := hsame 0
  have h1 := hsame 1
  have h2 := hsame 2
  have h3 := hsame 3
  simp only [Fin.val_zero, Fin.val_one] at h0 h1 h2 h3
  exact ⟨hbase, by omega, by omega⟩

/-- At a nonsingular shift, accepted faces with a common interior point
have the same lattice base and directions. -/
theorem accepted_faces_interior_unique (n p shift : Zeta8) (k l r s : ℕ)
    (hk : k < l) (hl : l < 4) (hr : r < s) (hs : s < 4)
    (hn : ∀ q m, m ∈ margins q shift → (m.a : ℝ) + m.b * Real.sqrt 2 ≠ 0)
    (hface : faceAccepted n shift k l = true)
    (hface' : faceAccepted p shift r s = true)
    (x y : ℝ) (hi : pageFaceInterior n k l x y) (hi' : pageFaceInterior p r s x y) :
    n = p ∧ k = r ∧ l = s := by
  apply faceDomains_interior_unique n p shift 0 0 k l r s hk hl hr hs
  · simpa using (faceAccepted_iff_domain n shift k l hk hl hn).mp hface
  · simpa using (faceAccepted_iff_domain p shift r s hr hs hn).mp hface'
  · exact hi
  · exact hi'

end Tessella.Exact.AmmannBeenkerWindow
