module

public import Tessella.Proofs.Tilings.Penrose.Substitution.WheelMultiplicity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle


/-!
# Tessella.Proofs.Tilings.Penrose.Substitution.WheelSeams

* **Assurance tier:** Exact model (Mathlib proof).
* **Proof boundary:** Proves properties of the exact mathematical model under standard axioms; does not verify host {name}`Float` pruning or rendering.
-/

@[expose] public section

namespace Tessella.Proofs

def SameOrderedSeam (left right : Triangle) : Prop :=
  left.kind = right.kind ∧ left.b = right.b ∧ left.c = right.c

def SameUnorderedSeam (left right : Triangle) : Prop :=
  left.kind = right.kind ∧ SameSeamSegment left right

def p2SeamAngleIndex (i : ℕ) (positive : Bool) : ℤ :=
  2 * (i : ℤ) + if positive then 1 else -1

def p3SeamAngleIndex (i : ℕ) (kind : Bool) : ℤ :=
  2 * (i : ℤ) + if (i % 2 = 0) = (kind = false) then 1 else -1

def wheelSeedSquare (radius : ℝ) : Box := ⟨-radius, -radius, radius, radius⟩

theorem wheel_ray_in_seed_square (radius angle : ℝ) (hr : 0 ≤ radius) :
    InBox (wheelRay radius angle) (wheelSeedSquare radius) := by
  have hc := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos angle) hr
  have hc' := mul_le_mul_of_nonneg_left (Real.cos_le_one angle) hr
  have hs := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin angle) hr
  have hs' := mul_le_mul_of_nonneg_left (Real.sin_le_one angle) hr
  simp only [InBox, wheelRay, wheelSeedSquare]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem p2_wheel_seed_in_square (radius rotation : ℝ) (i : ℕ) (positive : Bool)
    (hr : 0 ≤ radius) :
    TriangleInBox (p2WheelTriangle radius rotation i positive) (wheelSeedSquare radius) := by
  have ho : InBox wheelOrigin (wheelSeedSquare radius) := by
    simp [InBox, wheelOrigin, wheelSeedSquare]
    exact hr
  simp only [TriangleInBox, p2WheelTriangle]
  exact ⟨wheel_ray_in_seed_square radius _ hr, ho, wheel_ray_in_seed_square radius _ hr⟩

theorem p3_wheel_seed_in_square (radius rotation : ℝ) (i : ℕ) (hr : 0 ≤ radius) :
    TriangleInBox (p3WheelTriangle radius rotation i) (wheelSeedSquare radius) := by
  have ho : InBox wheelOrigin (wheelSeedSquare radius) := by
    simp [InBox, wheelOrigin, wheelSeedSquare]
    exact hr
  unfold p3WheelTriangle
  split <;> exact ⟨ho, wheel_ray_in_seed_square radius _ hr, wheel_ray_in_seed_square radius _ hr⟩

theorem descendantAt_in_box {step : Triangle → List Triangle} {root child : Triangle}
    {n : ℕ} {box : Box} (hroot : TriangleInBox root box)
    (hstep : ∀ parent, TriangleInBox parent box → ∀ next ∈ step parent, TriangleInBox next box)
    (hdesc : DescendantAt step n root child) : TriangleInBox child box := by
  induction hdesc with
  | zero => exact hroot
  | next _ hc ih => exact hstep _ (ih hroot) _ hc

theorem same_seam_pair_survives_seed_halo
    {step : Triangle → List Triangle} {radius : ℝ} {root other visible partner : Triangle}
    {target : Box} {n : ℕ} {p : ℂ} (hr : 0 ≤ radius)
    (hstep : ∀ parent, TriangleInBox parent (triangleBoundingBox parent) →
      ∀ child ∈ step parent, TriangleInBox child (triangleBoundingBox parent))
    (hv : DescendantAt step n root visible) (hw : DescendantAt step n other partner)
    (hbox : TriangleInBox visible (wheelSeedSquare radius))
    (hpbox : InBox p (triangleBoundingBox visible)) (htarget : InBox p target)
    (hs : SameUnorderedSeam visible partner) :
    DescendantAt (prunedChildren step (ExpandBox target (2 * radius))) n root visible ∧
    DescendantAt (prunedChildren step (ExpandBox target (2 * radius))) n other partner := by
  have hpoint : InBox p (wheelSeedSquare radius) := triangle_bounding_box_subset hbox hpbox
  have hb : InBox visible.b (wheelSeedSquare radius) := hbox.2.1
  have htarget' : InBox p (ExpandBox target (2 * radius)) := by
    simp only [InBox] at htarget
    simp only [InBox, ExpandBox]
    rcases htarget with ⟨hx₀, hx₁, hy₀, hy₁⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hhalo : InBox visible.b (ExpandBox target (2 * radius)) := by
    simp only [InBox, wheelSeedSquare] at hpoint hb
    simp only [InBox] at htarget
    simp only [InBox, ExpandBox]
    rcases hpoint with ⟨px₀, px₁, py₀, py₁⟩
    rcases hb with ⟨bx₀, bx₁, by₀, by₁⟩
    rcases htarget with ⟨tx₀, tx₁, ty₀, ty₁⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hshared : visible.b = partner.b ∨ visible.b = partner.c := by
    rcases hs.2 with ⟨hb, _⟩ | ⟨hb, _⟩
    · exact Or.inl hb
    · exact Or.inr hb
  have hpartnerbox : InBox visible.b (triangleBoundingBox partner) := by
    rcases hshared with h | h
    · rw [h]
      exact (triangle_in_bounding_box partner).2.1
    · rw [h]
      exact (triangle_in_bounding_box partner).2.2
  exact ⟨pruned_descendant_of_common_box_point hstep hv htarget' hpbox,
    pruned_descendant_of_common_box_point hstep hw hhalo hpartnerbox⟩

theorem p2_wheel_same_seam_pair_survives_seed_halo
    (radius rotation t : ℝ) (target : Box) (n i j : ℕ) (positive sign : Bool)
    (visible partner : Triangle) (p : ℂ) (hr : 0 ≤ radius) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hv : DescendantAt (fun tri => p2Children tri t) n
      (p2WheelTriangle radius rotation i positive) visible)
    (hw : DescendantAt (fun tri => p2Children tri t) n
      (p2WheelTriangle radius rotation j sign) partner)
    (hp : InBox p (triangleBoundingBox visible)) (htarget : InBox p target)
    (hs : SameUnorderedSeam visible partner) :
    DescendantAt (prunedChildren (fun tri => p2Children tri t) (ExpandBox target (2 * radius))) n
      (p2WheelTriangle radius rotation i positive) visible ∧
    DescendantAt (prunedChildren (fun tri => p2Children tri t) (ExpandBox target (2 * radius))) n
      (p2WheelTriangle radius rotation j sign) partner := by
  have hbox := descendantAt_in_box (p2_wheel_seed_in_square radius rotation i positive hr)
    (fun _ hp => p2_children_in_box hp ht₀ ht₁) hv
  exact same_seam_pair_survives_seed_halo hr
    (fun _ hp => p2_children_in_box hp ht₀ ht₁) hv hw hbox hp htarget hs

theorem p3_wheel_same_seam_pair_survives_seed_halo
    (radius rotation t : ℝ) (target : Box) (n i j : ℕ)
    (visible partner : Triangle) (p : ℂ) (hr : 0 ≤ radius) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hv : DescendantAt (fun tri => p3Children tri t) n
      (p3WheelTriangle radius rotation i) visible)
    (hw : DescendantAt (fun tri => p3Children tri t) n
      (p3WheelTriangle radius rotation j) partner)
    (hp : InBox p (triangleBoundingBox visible)) (htarget : InBox p target)
    (hs : SameUnorderedSeam visible partner) :
    DescendantAt (prunedChildren (fun tri => p3Children tri t) (ExpandBox target (2 * radius))) n
      (p3WheelTriangle radius rotation i) visible ∧
    DescendantAt (prunedChildren (fun tri => p3Children tri t) (ExpandBox target (2 * radius))) n
      (p3WheelTriangle radius rotation j) partner := by
  have hbox := descendantAt_in_box (p3_wheel_seed_in_square radius rotation i hr)
    (fun _ hp => p3_children_in_box hp ht₀ ht₁) hv
  exact same_seam_pair_survives_seed_halo hr
    (fun _ hp => p3_children_in_box hp ht₀ ht₁) hv hw hbox hp htarget hs

theorem p2_wheel_adjacent_same_seam (radius rotation : ℝ) (i : ℕ) :
    SameOrderedSeam (p2WheelTriangle radius rotation i true)
      (p2WheelTriangle radius rotation (i + 1) false) := by
  simp only [SameOrderedSeam, p2WheelTriangle, Bool.false_eq_true, reduceIte]
  have he : (2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 5 + rotation + -(Real.pi / 5) =
      (2 * Real.pi * (i : ℝ)) / 5 + rotation + Real.pi / 5 := by push_cast; ring
  rw [he]
  simp

theorem p2_wheel_seed_has_seam_partner (radius rotation : ℝ) (i : ℕ)
    (positive : Bool) (hi : i < 5) :
    ∃ (j : ℕ) (sign : Bool), j < 5 ∧ (i ≠ j ∨ positive ≠ sign) ∧
      SameOrderedSeam (p2WheelTriangle radius rotation i positive)
        (p2WheelTriangle radius rotation j sign) := by
  have closing : SameOrderedSeam (p2WheelTriangle radius rotation 4 true)
      (p2WheelTriangle radius rotation 0 false) := by
    have h := p2_wheel_adjacent_same_seam radius rotation 4
    norm_num only at h
    rw [p2_wheel_closes] at h
    exact h
  cases positive
  · by_cases hi0 : i = 0
    · subst i
      refine ⟨4, true, by omega, Or.inl (by omega), ?_⟩
      exact ⟨closing.1.symm, closing.2.1.symm, closing.2.2.symm⟩
    · have hprev : i - 1 + 1 = i := by omega
      have h := p2_wheel_adjacent_same_seam radius rotation (i - 1)
      rw [hprev] at h
      refine ⟨i - 1, true, by omega, Or.inl (by omega), ?_⟩
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · by_cases hlast : i = 4
    · subst i
      exact ⟨0, false, by omega, Or.inl (by omega), closing⟩
    · refine ⟨i + 1, false, by omega, Or.inl (by omega), ?_⟩
      exact p2_wheel_adjacent_same_seam radius rotation i

theorem p2_wheel_seed_has_distinct_seam_partner (radius rotation : ℝ) (i : ℕ)
    (positive : Bool) (hi : i < 5) (hr : radius ≠ 0) :
    ∃ (j : ℕ) (sign : Bool), j < 5 ∧ (i ≠ j ∨ positive ≠ sign) ∧
      p2WheelTriangle radius rotation i positive ≠ p2WheelTriangle radius rotation j sign ∧
      SameOrderedSeam (p2WheelTriangle radius rotation i positive)
        (p2WheelTriangle radius rotation j sign) := by
  obtain ⟨j, sign, hj, hidx, hs⟩ :=
    p2_wheel_seed_has_seam_partner radius rotation i positive hi
  have hne : p2WheelTriangle radius rotation i positive ≠ p2WheelTriangle radius rotation j sign := by
    intro heq
    obtain ⟨p, hp⟩ := triangle_interior_exists (p2WheelTriangle radius rotation i positive)
    have hp' : InTriangleInterior p (p2WheelTriangle radius rotation j sign).a
        (p2WheelTriangle radius rotation j sign).b (p2WheelTriangle radius rotation j sign).c := by
      rw [← heq]
      exact hp
    exact p2_wheel_pairwise_disjoint radius rotation i j positive sign hr hi hj hidx p hp hp'
  exact ⟨j, sign, hj, hidx, hne, hs⟩

theorem wheel_ray_ne_origin (radius angle : ℝ) (hr : radius ≠ 0) :
    wheelRay radius angle ≠ wheelOrigin := by
  intro heq
  have hx := congrArg Complex.re heq
  have hy := congrArg Complex.im heq
  change radius * Real.cos angle = 0 at hx
  change radius * Real.sin angle = 0 at hy
  have hc : Real.cos angle = 0 := (mul_eq_zero.mp hx).resolve_left hr
  have hs : Real.sin angle = 0 := (mul_eq_zero.mp hy).resolve_left hr
  have h := Real.sin_sq_add_cos_sq angle
  rw [hc, hs] at h
  norm_num at h

theorem p2_wheel_same_unordered_seam_c (radius rotation : ℝ) (i j : ℕ)
    (a b : Bool) (hr : radius ≠ 0)
    (h : SameUnorderedSeam (p2WheelTriangle radius rotation i a)
      (p2WheelTriangle radius rotation j b)) :
    (p2WheelTriangle radius rotation i a).c = (p2WheelTriangle radius rotation j b).c := by
  rcases h.2 with ⟨_, hc⟩ | ⟨hb, _⟩
  · exact hc
  · have hb' : (p2WheelTriangle radius rotation j b).c = wheelOrigin := by
      change wheelOrigin = (p2WheelTriangle radius rotation j b).c at hb
      exact hb.symm
    unfold p2WheelTriangle at hb'
    exact (wheel_ray_ne_origin radius _ hr hb').elim

theorem wheel_ray_equal_angles (radius a b : ℝ) (hr : radius ≠ 0)
    (h : wheelRay radius a = wheelRay radius b) :
    ∃ k : ℤ, a - b = 2 * Real.pi * k := by
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  change radius * Real.cos a = radius * Real.cos b at hx
  change radius * Real.sin a = radius * Real.sin b at hy
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr hx) (mul_left_cancel₀ hr hy))

theorem p2_wheel_equal_seam_angle_indices (radius rotation : ℝ) (i j : ℕ)
    (a b : Bool) (hr : radius ≠ 0)
    (h : (p2WheelTriangle radius rotation i a).c =
      (p2WheelTriangle radius rotation j b).c) :
    ∃ k : ℤ, p2SeamAngleIndex i a - p2SeamAngleIndex j b = 10 * k := by
  have angle (n : ℕ) (s : Bool) :
      (p2WheelTriangle radius rotation n s).c =
        wheelRay radius ((p2SeamAngleIndex n s : ℝ) * Real.pi / 5 + rotation) := by
    cases s <;> simp only [p2WheelTriangle, Bool.false_eq_true, reduceIte, p2SeamAngleIndex] <;>
      push_cast <;> congr 1 <;> ring
  rw [angle, angle] at h
  obtain ⟨k, hk⟩ := wheel_ray_equal_angles radius _ _ hr h
  have he : (((p2SeamAngleIndex i a : ℝ) - (p2SeamAngleIndex j b : ℝ)) / 5) * Real.pi =
      (2 * (k : ℝ)) * Real.pi := by nlinarith [hk]
  have he' : ((p2SeamAngleIndex i a : ℝ) - (p2SeamAngleIndex j b : ℝ)) / 5 =
      2 * (k : ℝ) := mul_right_cancel₀ (ne_of_gt Real.pi_pos) he
  have he'' : ((p2SeamAngleIndex i a : ℝ) - (p2SeamAngleIndex j b : ℝ)) =
      10 * (k : ℝ) := by linarith
  refine ⟨k, ?_⟩
  exact_mod_cast he''

theorem p2_wheel_seed_seam_partner_unique (radius rotation : ℝ) (i j k : ℕ)
    (a b c : Bool) (hr : radius ≠ 0) (hi : i < 5) (hj : j < 5) (hk : k < 5)
    (hne1 : p2WheelTriangle radius rotation i a ≠ p2WheelTriangle radius rotation j b)
    (hne2 : p2WheelTriangle radius rotation i a ≠ p2WheelTriangle radius rotation k c)
    (hs1 : SameUnorderedSeam (p2WheelTriangle radius rotation i a)
      (p2WheelTriangle radius rotation j b))
    (hs2 : SameUnorderedSeam (p2WheelTriangle radius rotation i a)
      (p2WheelTriangle radius rotation k c)) :
    j = k ∧ b = c := by
  have hab : i ≠ j ∨ a ≠ b := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    exact hne1 rfl
  have hac : i ≠ k ∨ a ≠ c := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    exact hne2 rfl
  obtain ⟨n, hn⟩ := p2_wheel_equal_seam_angle_indices radius rotation i j a b hr
    (p2_wheel_same_unordered_seam_c radius rotation i j a b hr hs1)
  obtain ⟨m, hm⟩ := p2_wheel_equal_seam_angle_indices radius rotation i k a c hr
    (p2_wheel_same_unordered_seam_c radius rotation i k a c hr hs2)
  cases a <;> cases b <;> cases c <;> simp [p2SeamAngleIndex] at * <;> omega

theorem p2_wheel_seed_has_unique_seam_partner (radius rotation : ℝ) (i : ℕ)
    (a : Bool) (hi : i < 5) (hr : radius ≠ 0) :
    ∃ j b, j < 5 ∧ p2WheelTriangle radius rotation i a ≠ p2WheelTriangle radius rotation j b ∧
      SameUnorderedSeam (p2WheelTriangle radius rotation i a) (p2WheelTriangle radius rotation j b) ∧
      ∀ k c, k < 5 → p2WheelTriangle radius rotation i a ≠ p2WheelTriangle radius rotation k c →
        SameUnorderedSeam (p2WheelTriangle radius rotation i a)
          (p2WheelTriangle radius rotation k c) → j = k ∧ b = c := by
  obtain ⟨j, b, hj, _, hne, hs⟩ :=
    p2_wheel_seed_has_distinct_seam_partner radius rotation i a hi hr
  have hs' : SameUnorderedSeam (p2WheelTriangle radius rotation i a)
      (p2WheelTriangle radius rotation j b) := ⟨hs.1, Or.inl ⟨hs.2.1, hs.2.2⟩⟩
  exact ⟨j, b, hj, hne, hs', fun k c hk hne' hs'' =>
    p2_wheel_seed_seam_partner_unique radius rotation i j k a b c hr hi hj hk hne hne' hs' hs''⟩

theorem p2_children_of_disjoint_parents_ne (left right l r : Triangle) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hl : l ∈ p2Children left t) (hr : r ∈ p2Children right t)
    (hd : ∀ p, InTriangleInterior p left.a left.b left.c →
      InTriangleInterior p right.a right.b right.c → False) : l ≠ r := by
  intro he
  subst r
  obtain ⟨p, hp⟩ := triangle_interior_exists l
  exact hd p (p2_step_interior left l p t ht₀ ht₁ hl hp)
    (p2_step_interior right l p t ht₀ ht₁ hr hp)

theorem p2_false_children_have_distinct_seam_partners (a b c d : ℂ) (t : ℝ)
    (child : Triangle) (ht₀ : 0 < t) (ht₁ : t < 1)
    (htri : TriangleNondegenerate ⟨false, a, b, c⟩)
    (hd : ∀ p, InTriangleInterior p a b c → InTriangleInterior p a b d → False)
    (hc : child ∈ p2Children ⟨false, a, b, c⟩ t) :
    ∃ partner, (partner ∈ p2Children ⟨false, a, b, c⟩ t ∨
      partner ∈ p2Children ⟨false, a, b, d⟩ t) ∧ child ≠ partner ∧
      SameOrderedSeam child partner := by
  have hn : lineMap a b t ≠ c := by
    intro he
    have hz : triangleDeterminant a b (lineMap a b t) = 0 := by
      simp [triangleDeterminant, lineMap]; ring
    rw [he] at hz
    exact htri hz
  have hc' := hc
  simp only [p2Children, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · refine ⟨⟨true, lineMap b d t, lineMap a b t, b⟩, Or.inr ?_, ?_, ?_⟩
    · simp [p2Children]
    · exact p2_children_of_disjoint_parents_ne ⟨false, a, b, c⟩ ⟨false, a, b, d⟩ _ _
        t ht₀ ht₁ hc' (by simp [p2Children]) hd
    · simp [SameOrderedSeam]
  · refine ⟨⟨false, c, a, lineMap b c t⟩, Or.inl ?_, ?_, ?_⟩
    · simp [p2Children]
    · intro he
      exact hn (congrArg Triangle.a he)
    · simp [SameOrderedSeam]
  · refine ⟨⟨false, lineMap a b t, a, lineMap b c t⟩, Or.inl ?_, ?_, ?_⟩
    · simp [p2Children]
    · intro he
      exact hn (congrArg Triangle.a he).symm
    · simp [SameOrderedSeam]

theorem p2_true_children_have_distinct_seam_partners (a b c d e : ℂ) (t : ℝ)
    (child : Triangle) (ht₀ : 0 < t) (ht₁ : t < 1)
    (htip : ∀ p, InTriangleInterior p a b c → InTriangleInterior p a d c → False)
    (hseam : ∀ p, InTriangleInterior p a b c → InTriangleInterior p e b c → False)
    (hc : child ∈ p2Children ⟨true, a, b, c⟩ t) :
    ∃ partner, (partner ∈ p2Children ⟨true, a, d, c⟩ t ∨
      partner ∈ p2Children ⟨true, e, b, c⟩ t) ∧ child ≠ partner ∧
      SameOrderedSeam child partner := by
  have hc' := hc
  simp only [p2Children, Bool.true_eq_false, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨⟨true, d, lineMap c a t, a⟩, Or.inl ?_, ?_, ?_⟩
    · simp [p2Children]
    · exact p2_children_of_disjoint_parents_ne ⟨true, a, b, c⟩ ⟨true, a, d, c⟩ _ _
        t ht₀ ht₁ hc' (by simp [p2Children]) htip
    · simp [SameOrderedSeam]
  · refine ⟨⟨false, lineMap c e t, c, b⟩, Or.inr ?_, ?_, ?_⟩
    · simp [p2Children]
    · exact p2_children_of_disjoint_parents_ne ⟨true, a, b, c⟩ ⟨true, e, b, c⟩ _ _
        t ht₀ ht₁ hc' (by simp [p2Children]) hseam
    · simp [SameOrderedSeam]

theorem p2_same_seam_alone_does_not_pair_children (t : ℝ) (ht : t < 1) :
    ∃ left right child : Triangle,
      TriangleNondegenerate left ∧ TriangleNondegenerate right ∧
      left ≠ right ∧ SameOrderedSeam left right ∧ child ∈ p2Children left t ∧
      ∀ partner, (partner ∈ p2Children left t ∨ partner ∈ p2Children right t) →
        SameUnorderedSeam child partner → partner = child := by
  let left : Triangle := ⟨false, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
  let right : Triangle := ⟨false, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
  let child : Triangle := ⟨true, ⟨t, 0⟩, ⟨0, 1 - t⟩, ⟨0, 0⟩⟩
  refine ⟨left, right, child, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [TriangleNondegenerate, triangleDeterminant, left]
  · norm_num [TriangleNondegenerate, triangleDeterminant, right]
  · intro h
    have hx := congrArg (fun tr : Triangle => tr.a.im) h
    norm_num [left, right] at hx
  · simp [SameOrderedSeam, left, right]
  · simp only [p2Children, left, child, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    left
    congr 1 <;> apply Complex.ext <;> simp [lineMap]
  · intro partner hp hs
    simp only [p2Children, left, right, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with h | h <;> rcases h with rfl | rfl | rfl <;>
      simp [child, SameUnorderedSeam, SameSeamSegment, Complex.ext_iff, lineMap] at hs
    · congr 1 <;> apply Complex.ext <;> simp [lineMap]
    · rcases hs with h | h <;> linarith

theorem p2_wheel_first_level_has_distinct_seam_partner (radius rotation t : ℝ)
    (i : ℕ) (positive : Bool) (hi : i < 5) (hr : radius ≠ 0)
    (ht₀ : 0 < t) (ht₁ : t < 1) (child : Triangle)
    (hc : child ∈ p2Children (p2WheelTriangle radius rotation i positive) t) :
    ∃ (j : ℕ) (sign : Bool) (partner : Triangle), j < 5 ∧
      partner ∈ p2Children (p2WheelTriangle radius rotation j sign) t ∧
      child ≠ partner ∧ SameOrderedSeam child partner := by
  let root := p2WheelTriangle radius rotation i positive
  let other := p2WheelTriangle radius rotation i (!positive)
  have he : root = ⟨false, root.a, root.b, root.c⟩ := by cases positive <;> rfl
  have he' : other = ⟨false, root.a, root.b, other.c⟩ := by cases positive <;> rfl
  have hn : TriangleNondegenerate root := p2_wheel_nondegenerate radius rotation i positive hr
  have hd : ∀ p, InTriangleInterior p root.a root.b root.c →
      InTriangleInterior p other.a other.b other.c → False := by
    apply p2_wheel_pairwise_disjoint radius rotation i i positive (!positive) hr hi hi
    right
    cases positive <;> decide
  change child ∈ p2Children root t at hc
  rw [he] at hc hn
  rw [he, he'] at hd
  obtain ⟨partner, hp | hp, hne, hs⟩ :=
    p2_false_children_have_distinct_seam_partners root.a root.b root.c other.c t child
      ht₀ ht₁ hn hd hc
  · have hp' : partner ∈ p2Children root t := by rw [he]; exact hp
    exact ⟨i, positive, partner, hi, hp', hne, hs⟩
  · have hp' : partner ∈ p2Children other t := by rw [he']; exact hp
    exact ⟨i, !positive, partner, hi, hp', hne, hs⟩

theorem p3_children_of_disjoint_parents_ne (left right l r : Triangle) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hl : l ∈ p3Children left t) (hr : r ∈ p3Children right t)
    (hd : ∀ p, InTriangleInterior p left.a left.b left.c →
      InTriangleInterior p right.a right.b right.c → False) : l ≠ r := by
  intro he
  subst r
  obtain ⟨p, hp⟩ := triangle_interior_exists l
  exact hd p (p3_step_interior left l p t ht₀ ht₁ hl hp)
    (p3_step_interior right l p t ht₀ ht₁ hr hp)

theorem p3_false_children_have_distinct_seam_partners (a b c d e : ℂ)
    (k₁ k₂ : Bool) (t : ℝ) (child : Triangle) (ht₀ : 0 < t) (ht₁ : t < 1)
    (h₁ : ∀ p, InTriangleInterior p a b c →
      InTriangleInterior p (if k₁ then b else a) (if k₁ then a else b) d → False)
    (h₂ : ∀ p, InTriangleInterior p a b c → InTriangleInterior p a e c → False)
    (hc : child ∈ p3Children ⟨false, a, b, c⟩ t) :
    ∃ partner, (partner ∈ p3Children ⟨k₁, if k₁ then b else a, if k₁ then a else b, d⟩ t ∨
      partner ∈ p3Children ⟨k₂, a, e, c⟩ t) ∧ child ≠ partner ∧ SameOrderedSeam child partner := by
  have hc' := hc
  simp only [p3Children, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · cases k₁
    · refine ⟨⟨false, d, lineMap a b t, b⟩, Or.inl ?_, ?_, ?_⟩
      · simp [p3Children]
      · exact p3_children_of_disjoint_parents_ne ⟨false, a, b, c⟩ ⟨false, a, b, d⟩
          _ _ t ht₀ ht₁ hc' (by simp [p3Children]) h₁
      · simp [SameOrderedSeam]
    · refine ⟨⟨false, lineMap a d t, lineMap a b t, b⟩, Or.inl ?_, ?_, ?_⟩
      · simp [p3Children]
      · exact p3_children_of_disjoint_parents_ne ⟨false, a, b, c⟩ ⟨true, b, a, d⟩
          _ _ t ht₀ ht₁ hc' (by simp [p3Children]) h₁
      · simp [SameOrderedSeam]
  · cases k₂
    · refine ⟨⟨true, lineMap a e t, c, a⟩, Or.inr ?_, ?_, ?_⟩
      · simp [p3Children]
      · exact p3_children_of_disjoint_parents_ne ⟨false, a, b, c⟩ ⟨false, a, e, c⟩
          _ _ t ht₀ ht₁ hc' (by simp [p3Children]) h₂
      · simp [SameOrderedSeam]
    · refine ⟨⟨true, lineMap e c t, c, a⟩, Or.inr ?_, ?_, ?_⟩
      · simp [p3Children]
      · exact p3_children_of_disjoint_parents_ne ⟨false, a, b, c⟩ ⟨true, a, e, c⟩
          _ _ t ht₀ ht₁ hc' (by simp [p3Children]) h₂
      · simp [SameOrderedSeam]

theorem p3_true_children_have_distinct_seam_partners (a b c d e f : ℂ)
    (k₁ k₃ : Bool) (t : ℝ) (child : Triangle) (ht₀ : 0 < t) (ht₁ : t < 1)
    (h₁ : ∀ p, InTriangleInterior p a b c → InTriangleInterior p a d c → False)
    (h₂ : ∀ p, InTriangleInterior p a b c → InTriangleInterior p e b c → False)
    (h₃ : ∀ p, InTriangleInterior p a b c →
      InTriangleInterior p (if k₃ then a else b) (if k₃ then b else a) f → False)
    (hc : child ∈ p3Children ⟨true, a, b, c⟩ t) :
    ∃ partner, (partner ∈ p3Children ⟨k₁, a, d, c⟩ t ∨
      partner ∈ p3Children ⟨true, e, b, c⟩ t ∨
      partner ∈ p3Children ⟨k₃, if k₃ then a else b, if k₃ then b else a, f⟩ t) ∧
      child ≠ partner ∧ SameOrderedSeam child partner := by
  have hc' := hc
  simp only [p3Children, Bool.true_eq_false, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · cases k₁
    · refine ⟨⟨true, lineMap a d t, c, a⟩, Or.inl ?_, ?_, ?_⟩
      · simp [p3Children]
      · exact p3_children_of_disjoint_parents_ne ⟨true, a, b, c⟩ ⟨false, a, d, c⟩
          _ _ t ht₀ ht₁ hc' (by simp [p3Children]) h₁
      · simp [SameOrderedSeam]
    · refine ⟨⟨true, lineMap d c t, c, a⟩, Or.inl ?_, ?_, ?_⟩
      · simp [p3Children]
      · exact p3_children_of_disjoint_parents_ne ⟨true, a, b, c⟩ ⟨true, a, d, c⟩
          _ _ t ht₀ ht₁ hc' (by simp [p3Children]) h₁
      · simp [SameOrderedSeam]
  · refine ⟨⟨true, lineMap b e t, lineMap b c t, b⟩, Or.inr (Or.inl ?_), ?_, ?_⟩
    · simp [p3Children]
    · exact p3_children_of_disjoint_parents_ne ⟨true, a, b, c⟩ ⟨true, e, b, c⟩
        _ _ t ht₀ ht₁ hc' (by simp [p3Children]) h₂
    · simp [SameOrderedSeam]
  · cases k₃
    · refine ⟨⟨false, f, lineMap b a t, a⟩, Or.inr (Or.inr ?_), ?_, ?_⟩
      · simp [p3Children]
      · exact p3_children_of_disjoint_parents_ne ⟨true, a, b, c⟩ ⟨false, b, a, f⟩
          _ _ t ht₀ ht₁ hc' (by simp [p3Children]) h₃
      · simp [SameOrderedSeam]
    · refine ⟨⟨false, lineMap b f t, lineMap b a t, a⟩, Or.inr (Or.inr ?_), ?_, ?_⟩
      · simp [p3Children]
      · exact p3_children_of_disjoint_parents_ne ⟨true, a, b, c⟩ ⟨true, a, b, f⟩
          _ _ t ht₀ ht₁ hc' (by simp [p3Children]) h₃
      · simp [SameOrderedSeam]

theorem p3_wheel_even_neighbor_child_seam (radius rotation t : ℝ) (i : ℕ)
    (heven : i % 2 = 0) :
    ∃ l r, l ∈ p3Children (p3WheelTriangle radius rotation i) t ∧
      r ∈ p3Children (p3WheelTriangle radius rotation (i + 1)) t ∧
      SameOrderedSeam l r ∧ l.kind = false := by
  have hodd : (i + 1) % 2 ≠ 0 := by omega
  let left := p3WheelTriangle radius rotation i
  let right := p3WheelTriangle radius rotation (i + 1)
  have heq : left.b = right.b := by
    have angle : ((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation =
        ((2 * ((i + 1 : ℕ) : ℝ) - 1) * Real.pi) / 10 + rotation := by push_cast; ring
    simp only [left, right, p3WheelTriangle, heven, hodd, ↓reduceIte]
    rw [angle]
  refine ⟨⟨false, left.c, lineMap left.a left.b t, left.b⟩,
    ⟨false, right.c, lineMap right.a right.b t, right.b⟩, ?_, ?_, ?_, rfl⟩
  · simp [left, p3WheelTriangle, heven, p3Children]
  · simp [right, p3WheelTriangle, hodd, p3Children]
  · simp only [SameOrderedSeam]
    have ha : left.a = right.a := by simp [left, right, p3WheelTriangle, heven, hodd]
    exact ⟨trivial, by rw [ha, heq], heq⟩

theorem p3_wheel_odd_neighbor_child_seam (radius rotation t : ℝ) (i : ℕ)
    (hodd : i % 2 ≠ 0) :
    ∃ l r, l ∈ p3Children (p3WheelTriangle radius rotation i) t ∧
      r ∈ p3Children (p3WheelTriangle radius rotation (i + 1)) t ∧
      SameOrderedSeam l r ∧ l.kind = true := by
  have heven : (i + 1) % 2 = 0 := by omega
  let left := p3WheelTriangle radius rotation i
  let right := p3WheelTriangle radius rotation (i + 1)
  have heq : left.c = right.c := by
    have angle : ((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation =
        ((2 * ((i + 1 : ℕ) : ℝ) - 1) * Real.pi) / 10 + rotation := by push_cast; ring
    simp only [left, right, p3WheelTriangle, heven, hodd, ↓reduceIte]
    rw [angle]
  refine ⟨⟨true, lineMap left.a left.b t, left.c, left.a⟩,
    ⟨true, lineMap right.a right.b t, right.c, right.a⟩, ?_, ?_, ?_, rfl⟩
  · simp [left, p3WheelTriangle, hodd, p3Children]
  · simp [right, p3WheelTriangle, heven, p3Children]
  · simp only [SameOrderedSeam]
    have ha : left.a = right.a := by simp [left, right, p3WheelTriangle, hodd, heven]
    exact ⟨trivial, heq, ha⟩

theorem p3_wheel_neighbor_child_seam (radius rotation t : ℝ) (i : ℕ) :
    ∃ l r, l ∈ p3Children (p3WheelTriangle radius rotation i) t ∧
      r ∈ p3Children (p3WheelTriangle radius rotation (i + 1)) t ∧ SameOrderedSeam l r := by
  by_cases h : i % 2 = 0
  · obtain ⟨l, r, hl, hr, hs, _⟩ := p3_wheel_even_neighbor_child_seam radius rotation t i h
    exact ⟨l, r, hl, hr, hs⟩
  · obtain ⟨l, r, hl, hr, hs, _⟩ := p3_wheel_odd_neighbor_child_seam radius rotation t i h
    exact ⟨l, r, hl, hr, hs⟩

theorem p3_wheel_neighbor_children_distinct (radius rotation t : ℝ) (i : ℕ)
    (hr : radius ≠ 0) (ht₀ : 0 < t) (ht₁ : t < 1)
    {left right : Triangle}
    (hl : left ∈ p3Children (p3WheelTriangle radius rotation i) t)
    (hr' : right ∈ p3Children (p3WheelTriangle radius rotation (i + 1)) t) :
    left ≠ right := by
  intro heq
  subst right
  obtain ⟨p, hp⟩ := triangle_interior_exists left
  exact p3_wheel_adjacent_disjoint radius rotation i hr p
    (p3_step_interior _ _ p t ht₀ ht₁ hl hp)
    (p3_step_interior _ _ p t ht₀ ht₁ hr' hp)

theorem p3_seed_children_unique_kind (root left right : Triangle) (t : ℝ)
    (hk : root.kind = false) (hl : left ∈ p3Children root t)
    (hr : right ∈ p3Children root t) (hs : left.kind = right.kind) : left = right := by
  cases root with
  | mk kind a b c =>
    cases kind with
    | false =>
      simp only [p3Children, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hl hr
      rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> simp_all
    | true => simp at hk

theorem p3_wheel_child_seam_ray (radius rotation t : ℝ) (i : ℕ) (child : Triangle)
    (hc : child ∈ p3Children (p3WheelTriangle radius rotation i) t) :
    (if child.kind then child.b else child.c) =
      wheelRay radius ((p3SeamAngleIndex i child.kind : ℝ) * Real.pi / 10 + rotation) := by
  by_cases he : i % 2 = 0 <;> simp only [p3WheelTriangle, he, ↓reduceIte, p3Children,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  all_goals rcases hc with rfl | rfl
  all_goals simp only [p3SeamAngleIndex, he, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  all_goals push_cast; simp [sub_eq_add_neg]

theorem p3_wheel_equal_child_seam_angle_indices (radius rotation t : ℝ) (i j : ℕ)
    (left right : Triangle) (hr : radius ≠ 0)
    (hl : left ∈ p3Children (p3WheelTriangle radius rotation i) t)
    (hright : right ∈ p3Children (p3WheelTriangle radius rotation j) t)
    (hs : SameOrderedSeam left right) :
    ∃ k : ℤ, p3SeamAngleIndex i left.kind - p3SeamAngleIndex j left.kind = 20 * k := by
  have he : (if left.kind then left.b else left.c) =
      (if right.kind then right.b else right.c) := by
    rw [← hs.1, hs.2.1, hs.2.2]
  rw [p3_wheel_child_seam_ray radius rotation t i left hl,
    p3_wheel_child_seam_ray radius rotation t j right hright, ← hs.1] at he
  obtain ⟨k, hk⟩ := wheel_ray_equal_angles radius _ _ hr he
  have he' : (((p3SeamAngleIndex i left.kind : ℝ) - (p3SeamAngleIndex j left.kind : ℝ)) /
      10) * Real.pi = (2 * (k : ℝ)) * Real.pi := by nlinarith [hk]
  have he'' := mul_right_cancel₀ (ne_of_gt Real.pi_pos) he'
  have he''' : ((p3SeamAngleIndex i left.kind : ℝ) - (p3SeamAngleIndex j left.kind : ℝ)) =
      20 * (k : ℝ) := by linarith
  refine ⟨k, ?_⟩
  exact_mod_cast he'''

theorem p3_wheel_first_level_seam_partner_root_unique (radius rotation t : ℝ)
    (i j k : ℕ) (left middle right : Triangle) (hr : radius ≠ 0)
    (hi : i < 10) (hj : j < 10) (hk : k < 10)
    (hli : left ∈ p3Children (p3WheelTriangle radius rotation i) t)
    (hmj : middle ∈ p3Children (p3WheelTriangle radius rotation j) t)
    (hrk : right ∈ p3Children (p3WheelTriangle radius rotation k) t)
    (hne1 : left ≠ middle) (hne2 : left ≠ right)
    (hs1 : SameOrderedSeam left middle) (hs2 : SameOrderedSeam left right) : j = k := by
  have hroot (n : ℕ) : (p3WheelTriangle radius rotation n).kind = false := by
    unfold p3WheelTriangle
    split <;> rfl
  have hij : i ≠ j := by
    intro h
    subst j
    exact hne1 (p3_seed_children_unique_kind _ _ _ t (hroot i) hli hmj hs1.1)
  have hik : i ≠ k := by
    intro h
    subst k
    exact hne2 (p3_seed_children_unique_kind _ _ _ t (hroot i) hli hrk hs2.1)
  obtain ⟨n, hn⟩ :=
    p3_wheel_equal_child_seam_angle_indices radius rotation t i j left middle hr hli hmj hs1
  obtain ⟨m, hm⟩ :=
    p3_wheel_equal_child_seam_angle_indices radius rotation t i k left right hr hli hrk hs2
  cases hkind : left.kind <;> by_cases he : i % 2 = 0 <;> by_cases hf : j % 2 = 0 <;>
    by_cases hg : k % 2 = 0 <;> simp [p3SeamAngleIndex, hkind, he, hf, hg] at * <;> omega

theorem p3_wheel_next_child_seam (radius rotation t : ℝ) (i : ℕ) (hi : i < 10) :
    ∃ l r, l ∈ p3Children (p3WheelTriangle radius rotation i) t ∧
      r ∈ p3Children (p3WheelTriangle radius rotation ((i + 1) % 10)) t ∧
      SameOrderedSeam l r ∧ l.kind = decide (i % 2 ≠ 0) := by
  have hstep : ∃ l r, l ∈ p3Children (p3WheelTriangle radius rotation i) t ∧
      r ∈ p3Children (p3WheelTriangle radius rotation (i + 1)) t ∧
      SameOrderedSeam l r ∧ l.kind = decide (i % 2 ≠ 0) := by
    by_cases h : i % 2 = 0
    · obtain ⟨l, r, hl, hr, hs, hk⟩ :=
        p3_wheel_even_neighbor_child_seam radius rotation t i h
      exact ⟨l, r, hl, hr, hs, by simpa [h] using hk⟩
    · obtain ⟨l, r, hl, hr, hs, hk⟩ :=
        p3_wheel_odd_neighbor_child_seam radius rotation t i h
      exact ⟨l, r, hl, hr, hs, by simpa [h] using hk⟩
  by_cases hlast : i = 9
  · subst i
    norm_num only at hstep ⊢
    rwa [p3_wheel_closes] at hstep
  · have heq : (i + 1) % 10 = i + 1 := by omega
    rwa [heq]

theorem p3_wheel_previous_child_seam (radius rotation t : ℝ) (i : ℕ) (hi : i < 10) :
    ∃ l r, l ∈ p3Children (p3WheelTriangle radius rotation i) t ∧
      r ∈ p3Children (p3WheelTriangle radius rotation ((i + 9) % 10)) t ∧
      SameOrderedSeam l r ∧ l.kind = !(decide (i % 2 ≠ 0)) := by
  let prev := (i + 9) % 10
  have hp : prev < 10 := Nat.mod_lt _ (by decide)
  have heq : (prev + 1) % 10 = i := by dsimp [prev]; omega
  have hpbit : decide (prev % 2 ≠ 0) = !(decide (i % 2 ≠ 0)) := by
    by_cases h1 : prev % 2 = 0 <;> by_cases h2 : i % 2 = 0
    · dsimp [prev] at h1
      omega
    · simp [h1, h2]
    · simp [h1, h2]
    · dsimp [prev] at h1
      omega
  obtain ⟨l, r, hl, hr, hs, hk⟩ := p3_wheel_next_child_seam radius rotation t prev hp
  rw [heq] at hr
  refine ⟨r, l, hr, hl, ?_, ?_⟩
  · exact ⟨hs.1.symm, hs.2.1.symm, hs.2.2.symm⟩
  · rw [← hs.1, hk, hpbit]

theorem p3_wheel_first_level_has_seam_partner (radius rotation t : ℝ) (i : ℕ) (hi : i < 10)
    (child : Triangle) (hc : child ∈ p3Children (p3WheelTriangle radius rotation i) t) :
    ∃ j partner, j < 10 ∧ i ≠ j ∧ partner ∈ p3Children (p3WheelTriangle radius rotation j) t ∧
      SameOrderedSeam child partner := by
  obtain ⟨l, r, hl, hr, hs, hk⟩ := p3_wheel_next_child_seam radius rotation t i hi
  obtain ⟨l', r', hl', hr', hs', hk'⟩ :=
    p3_wheel_previous_child_seam radius rotation t i hi
  have hroot : (p3WheelTriangle radius rotation i).kind = false := by
    unfold p3WheelTriangle
    split <;> rfl
  have hcases : child.kind = decide (i % 2 ≠ 0) ∨
      child.kind = !(decide (i % 2 ≠ 0)) := by
    cases hbit : decide (i % 2 ≠ 0) <;> cases hknd : child.kind <;> simp_all
  rcases hcases with hknd | hknd
  · have heq : child = l :=
      p3_seed_children_unique_kind _ _ _ t hroot hc hl (hknd.trans hk.symm)
    subst l
    exact ⟨(i + 1) % 10, r, by omega, by omega, hr, hs⟩
  · have heq : child = l' :=
      p3_seed_children_unique_kind _ _ _ t hroot hc hl' (hknd.trans hk'.symm)
    subst l'
    exact ⟨(i + 9) % 10, r', by omega, by omega, hr', hs'⟩

theorem p3_wheel_first_level_has_distinct_seam_partner (radius rotation t : ℝ)
    (i : ℕ) (hi : i < 10) (hr : radius ≠ 0) (ht₀ : 0 < t) (ht₁ : t < 1)
    (child : Triangle) (hc : child ∈ p3Children (p3WheelTriangle radius rotation i) t) :
    ∃ j partner, j < 10 ∧ i ≠ j ∧ partner ∈ p3Children (p3WheelTriangle radius rotation j) t ∧
      child ≠ partner ∧ SameOrderedSeam child partner := by
  obtain ⟨j, partner, hj, hij, hp, hs⟩ :=
    p3_wheel_first_level_has_seam_partner radius rotation t i hi child hc
  have hne : child ≠ partner := by
    intro heq
    subst partner
    obtain ⟨p, hp'⟩ := triangle_interior_exists child
    exact p3_wheel_pairwise_disjoint radius rotation i j hr hi hj hij p
      (p3_step_interior _ _ p t ht₀ ht₁ hc hp')
      (p3_step_interior _ _ p t ht₀ ht₁ hp hp')
  exact ⟨j, partner, hj, hij, hp, hne, hs⟩

theorem p3_wheel_first_level_has_unique_seam_partner (radius rotation t : ℝ)
    (i : ℕ) (hi : i < 10) (hr : radius ≠ 0) (ht₀ : 0 < t) (ht₁ : t < 1)
    (child : Triangle) (hc : child ∈ p3Children (p3WheelTriangle radius rotation i) t) :
    ∃ j partner, j < 10 ∧ i ≠ j ∧
      partner ∈ p3Children (p3WheelTriangle radius rotation j) t ∧ child ≠ partner ∧
      SameOrderedSeam child partner ∧
      ∀ k other, k < 10 → other ∈ p3Children (p3WheelTriangle radius rotation k) t →
        child ≠ other → SameOrderedSeam child other → j = k ∧ partner = other := by
  obtain ⟨j, partner, hj, hij, hp, hne, hs⟩ :=
    p3_wheel_first_level_has_distinct_seam_partner radius rotation t i hi hr ht₀ ht₁ child hc
  refine ⟨j, partner, hj, hij, hp, hne, hs, ?_⟩
  intro k other hk ho hne' hs'
  have hjk := p3_wheel_first_level_seam_partner_root_unique radius rotation t i j k
    child partner other hr hi hj hk hc hp ho hne hne' hs hs'
  subst k
  have hroot : (p3WheelTriangle radius rotation j).kind = false := by
    unfold p3WheelTriangle
    split <;> rfl
  exact ⟨rfl, p3_seed_children_unique_kind _ _ _ t hroot hp ho (hs.1.symm.trans hs'.1)⟩

theorem wheel_ray_squared_distance_origin (radius angle : ℝ) :
    squaredDistance (wheelRay radius angle) wheelOrigin = radius ^ 2 := by
  simp [squaredDistance_eq, wheelRay, wheelOrigin]
  nlinarith [Real.sin_sq_add_cos_sq angle]

theorem lerp_origin_wheel_ray (radius angle t : ℝ) :
    lineMap wheelOrigin (wheelRay radius angle) t = wheelRay (t * radius) angle := by
  apply Complex.ext <;> simp [lineMap, wheelOrigin, wheelRay] <;> ring

theorem lerp_wheel_ray_origin (radius angle t : ℝ) :
    lineMap (wheelRay radius angle) wheelOrigin t = wheelRay ((1 - t) * radius) angle := by
  apply Complex.ext <;> simp [lineMap, wheelOrigin, wheelRay] <;> ring

theorem p2_wheel_child_seam_b (radius rotation t : ℝ) (i : ℕ) (positive : Bool)
    (child : Triangle) (hc : child ∈ p2Children (p2WheelTriangle radius rotation i positive) t) :
    child.b = wheelRay (if child.kind then (1 - t) * radius else radius)
      ((2 * Real.pi * (i : ℝ)) / 5 + rotation) := by
  simp only [p2WheelTriangle, p2Children, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simp [lerp_wheel_ray_origin]
  · simp
  · simp

theorem p2_wheel_child_same_seam_root_index (radius rotation t : ℝ) (i j : ℕ)
    (positive sign : Bool) (left right : Triangle) (hr : radius ≠ 0) (ht : t < 1)
    (hi : i < 5) (hj : j < 5)
    (hl : left ∈ p2Children (p2WheelTriangle radius rotation i positive) t)
    (hright : right ∈ p2Children (p2WheelTriangle radius rotation j sign) t)
    (hs : SameOrderedSeam left right) : i = j := by
  have hrad : (if left.kind then (1 - t) * radius else radius) ≠ 0 := by
    cases hk : left.kind <;> simp [hr, ne_of_gt (show 0 < 1 - t by linarith)]
  have he : wheelRay (if left.kind then (1 - t) * radius else radius)
      ((2 * Real.pi * (i : ℝ)) / 5 + rotation) =
      wheelRay (if left.kind then (1 - t) * radius else radius)
        ((2 * Real.pi * (j : ℝ)) / 5 + rotation) := by
    have hl' := p2_wheel_child_seam_b radius rotation t i positive left hl
    have hr' := p2_wheel_child_seam_b radius rotation t j sign right hright
    rw [← hs.1] at hr'
    exact hl'.symm.trans (hs.2.1.trans hr')
  obtain ⟨k, hk⟩ := wheel_ray_equal_angles _ _ _ hrad he
  have he' : ((i : ℝ) - (j : ℝ)) / 5 * Real.pi = (k : ℝ) * Real.pi := by nlinarith [hk]
  have he'' := mul_right_cancel₀ (ne_of_gt Real.pi_pos) he'
  have he''' : ((i : ℝ) - (j : ℝ)) = 5 * (k : ℝ) := by linarith
  have hz : (i : ℤ) - (j : ℤ) = 5 * k := by exact_mod_cast he'''
  omega

theorem p2_wheel_false_child_seam_c (radius rotation t : ℝ) (i : ℕ) (positive : Bool)
    (child : Triangle) (hc : child ∈ p2Children (p2WheelTriangle radius rotation i positive) t)
    (hk : child.kind = false) :
    child.c = wheelRay (t * radius) ((p2SeamAngleIndex i positive : ℝ) * Real.pi / 5 + rotation) := by
  have angle : (2 * Real.pi * (i : ℝ)) / 5 + rotation +
      (if positive then Real.pi / 5 else -(Real.pi / 5)) =
      (p2SeamAngleIndex i positive : ℝ) * Real.pi / 5 + rotation := by
    cases positive <;>
      simp only [p2SeamAngleIndex, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
  simp only [p2WheelTriangle, p2Children, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simp at hk
  · simp only [lerp_origin_wheel_ray]
    rw [angle]
  · simp only [lerp_origin_wheel_ray]
    rw [angle]

theorem p2_wheel_false_children_same_seam_sign (radius rotation t : ℝ) (i : ℕ)
    (positive sign : Bool) (left right : Triangle) (hr : radius ≠ 0) (ht : 0 < t)
    (hl : left ∈ p2Children (p2WheelTriangle radius rotation i positive) t)
    (hright : right ∈ p2Children (p2WheelTriangle radius rotation i sign) t)
    (hs : SameOrderedSeam left right) (hk : left.kind = false) : positive = sign := by
  have he : wheelRay (t * radius)
      ((p2SeamAngleIndex i positive : ℝ) * Real.pi / 5 + rotation) =
      wheelRay (t * radius) ((p2SeamAngleIndex i sign : ℝ) * Real.pi / 5 + rotation) := by
    have hl' := p2_wheel_false_child_seam_c radius rotation t i positive left hl hk
    have hr' := p2_wheel_false_child_seam_c radius rotation t i sign right hright
      (hs.1.symm.trans hk)
    exact hl'.symm.trans (hs.2.2.trans hr')
  obtain ⟨k, hk'⟩ := wheel_ray_equal_angles _ _ _ (mul_ne_zero (ne_of_gt ht) hr) he
  have he' : (((p2SeamAngleIndex i positive : ℝ) - (p2SeamAngleIndex i sign : ℝ)) / 5) *
      Real.pi = (2 * (k : ℝ)) * Real.pi := by nlinarith [hk']
  have he'' := mul_right_cancel₀ (ne_of_gt Real.pi_pos) he'
  have he''' : ((p2SeamAngleIndex i positive : ℝ) - (p2SeamAngleIndex i sign : ℝ)) =
      10 * (k : ℝ) := by linarith
  have hz : p2SeamAngleIndex i positive - p2SeamAngleIndex i sign = 10 * k := by
    exact_mod_cast he'''
  cases positive <;> cases sign <;> simp [p2SeamAngleIndex] at * <;> omega

theorem p2_seed_children_unique_true (root left right : Triangle) (t : ℝ)
    (hr : root.kind = false) (hl : left ∈ p2Children root t) (hright : right ∈ p2Children root t)
    (hlkind : left.kind = true) (hrkind : right.kind = true) : left = right := by
  cases root with
  | mk kind a b c =>
    cases kind with
    | true => simp at hr
    | false =>
      simp only [p2Children, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hl hright
      rcases hl with rfl | rfl | rfl <;> rcases hright with rfl | rfl | rfl <;> simp_all

theorem p2_seed_children_unique_other_false (root left middle right : Triangle) (t : ℝ)
    (hr : root.kind = false) (hl : left ∈ p2Children root t)
    (hm : middle ∈ p2Children root t) (hright : right ∈ p2Children root t)
    (hlkind : left.kind = false) (hmkind : middle.kind = false) (hrkind : right.kind = false)
    (hlm : left ≠ middle) (hlr : left ≠ right) : middle = right := by
  cases root with
  | mk kind a b c =>
    cases kind with
    | true => simp at hr
    | false =>
      simp only [p2Children, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hl hm hright
      rcases hl with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl <;>
        rcases hright with rfl | rfl | rfl <;> simp_all

theorem p2_wheel_first_level_ordered_seam_partner_unique (radius rotation t : ℝ)
    (i j k : ℕ) (positive sign otherSign : Bool) (left middle right : Triangle)
    (hr : radius ≠ 0) (ht₀ : 0 < t) (ht₁ : t < 1) (hi : i < 5) (hj : j < 5) (hk : k < 5)
    (hl : left ∈ p2Children (p2WheelTriangle radius rotation i positive) t)
    (hm : middle ∈ p2Children (p2WheelTriangle radius rotation j sign) t)
    (hright : right ∈ p2Children (p2WheelTriangle radius rotation k otherSign) t)
    (hlm : left ≠ middle) (hlr : left ≠ right)
    (hsm : SameOrderedSeam left middle) (hsr : SameOrderedSeam left right) :
    j = k ∧ sign = otherSign ∧ middle = right := by
  have hij := p2_wheel_child_same_seam_root_index radius rotation t i j positive sign
    left middle hr ht₁ hi hj hl hm hsm
  have hik := p2_wheel_child_same_seam_root_index radius rotation t i k positive otherSign
    left right hr ht₁ hi hk hl hright hsr
  subst j
  subst k
  have hroot (q : Bool) : (p2WheelTriangle radius rotation i q).kind = false := rfl
  cases hkind : left.kind with
  | false =>
    have hps := p2_wheel_false_children_same_seam_sign radius rotation t i positive sign
      left middle hr ht₀ hl hm hsm hkind
    have hpo := p2_wheel_false_children_same_seam_sign radius rotation t i positive otherSign
      left right hr ht₀ hl hright hsr hkind
    subst sign
    subst otherSign
    exact ⟨rfl, rfl, p2_seed_children_unique_other_false _ _ _ _ t (hroot positive)
      hl hm hright hkind (hsm.1.symm.trans hkind) (hsr.1.symm.trans hkind) hlm hlr⟩
  | true =>
    have hps : positive ≠ sign := by
      intro he
      subst sign
      exact hlm (p2_seed_children_unique_true _ _ _ t (hroot positive) hl hm hkind
        (hsm.1.symm.trans hkind))
    have hpo : positive ≠ otherSign := by
      intro he
      subst otherSign
      exact hlr (p2_seed_children_unique_true _ _ _ t (hroot positive) hl hright hkind
        (hsr.1.symm.trans hkind))
    have hso : sign = otherSign := by cases positive <;> cases sign <;> cases otherSign <;> simp_all
    subst otherSign
    exact ⟨rfl, rfl, p2_seed_children_unique_true _ _ _ t (hroot sign) hm hright
      (hsm.1.symm.trans hkind) (hsr.1.symm.trans hkind)⟩

theorem p2_wheel_child_seam_distances (radius rotation t : ℝ) (i : ℕ) (positive : Bool)
    (child : Triangle) (hc : child ∈ p2Children (p2WheelTriangle radius rotation i positive) t) :
    squaredDistance child.b wheelOrigin =
        (if child.kind then ((1 - t) * radius) ^ 2 else radius ^ 2) ∧
    squaredDistance child.c wheelOrigin = (if child.kind then 0 else (t * radius) ^ 2) := by
  simp only [p2WheelTriangle, p2Children, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  all_goals simp only [lerp_wheel_ray_origin, lerp_origin_wheel_ray,
    wheel_ray_squared_distance_origin, Bool.false_eq_true, ↓reduceIte]
  all_goals simp [squaredDistance, wheelOrigin]

theorem p2_wheel_child_unordered_seam_is_ordered (radius rotation t : ℝ) (i j : ℕ)
    (positive sign : Bool) (left right : Triangle) (hr : radius ≠ 0) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hl : left ∈ p2Children (p2WheelTriangle radius rotation i positive) t)
    (hright : right ∈ p2Children (p2WheelTriangle radius rotation j sign) t)
    (hs : SameUnorderedSeam left right) : SameOrderedSeam left right := by
  rcases hs with ⟨hk, h | ⟨hb, hc⟩⟩
  · exact ⟨hk, h⟩
  · have hl' := p2_wheel_child_seam_distances radius rotation t i positive left hl
    have hr' := p2_wheel_child_seam_distances radius rotation t j sign right hright
    rw [hb, hc] at hl'
    rw [← hk] at hr'
    have he : (if left.kind then ((1 - t) * radius) ^ 2 else radius ^ 2) =
        (if left.kind then 0 else (t * radius) ^ 2) := hl'.1.symm.trans hr'.2
    cases hkind : left.kind with
    | false =>
      simp only [hkind, Bool.false_eq_true, ↓reduceIte] at he
      have he' : radius = t * radius ∨ radius = -(t * radius) :=
        sq_eq_sq_iff_eq_or_eq_neg.mp he
      rcases he' with he' | he' <;> nlinarith [mul_self_pos.mpr hr]
    | true =>
      simp only [hkind, ↓reduceIte] at he
      have hne : (1 - t) * radius ≠ 0 :=
        mul_ne_zero (ne_of_gt (show 0 < 1 - t by linarith)) hr
      exact (ne_of_gt (sq_pos_of_ne_zero hne) he).elim

theorem p2_wheel_first_level_has_unique_unordered_seam_partner (radius rotation t : ℝ)
    (i : ℕ) (positive : Bool) (hi : i < 5) (hr : radius ≠ 0) (ht₀ : 0 < t) (ht₁ : t < 1)
    (child : Triangle) (hc : child ∈ p2Children (p2WheelTriangle radius rotation i positive) t) :
    ∃ (j : ℕ) (sign : Bool) (partner : Triangle), j < 5 ∧
      partner ∈ p2Children (p2WheelTriangle radius rotation j sign) t ∧ child ≠ partner ∧
      SameUnorderedSeam child partner ∧
      ∀ k otherSign other, k < 5 →
        other ∈ p2Children (p2WheelTriangle radius rotation k otherSign) t →
        child ≠ other → SameUnorderedSeam child other →
          j = k ∧ sign = otherSign ∧ partner = other := by
  obtain ⟨j, sign, partner, hj, hm, hne, hs⟩ :=
    p2_wheel_first_level_has_distinct_seam_partner radius rotation t i positive hi hr ht₀ ht₁ child hc
  refine ⟨j, sign, partner, hj, hm, hne, ⟨hs.1, Or.inl ⟨hs.2.1, hs.2.2⟩⟩, ?_⟩
  intro k otherSign other hk ho hne' hs'
  exact p2_wheel_first_level_ordered_seam_partner_unique radius rotation t
    i j k positive sign otherSign child partner other hr ht₀ ht₁ hi hj hk hc hm ho hne hne' hs
    (p2_wheel_child_unordered_seam_is_ordered radius rotation t i k positive otherSign child other
      hr ht₀ ht₁ hc ho hs')

theorem p3_wheel_child_seam_distances (radius rotation t : ℝ) (i : ℕ) (child : Triangle)
    (hc : child ∈ p3Children (p3WheelTriangle radius rotation i) t) :
    squaredDistance child.b wheelOrigin = (if child.kind then radius ^ 2 else (t * radius) ^ 2) ∧
    squaredDistance child.c wheelOrigin = (if child.kind then 0 else radius ^ 2) := by
  by_cases he : i % 2 = 0 <;> simp only [p3WheelTriangle, he, ↓reduceIte, p3Children,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  all_goals rcases hc with rfl | rfl
  all_goals simp only [lerp_origin_wheel_ray, wheel_ray_squared_distance_origin,
    Bool.false_eq_true, ↓reduceIte]
  all_goals simp [squaredDistance, wheelOrigin]

theorem p3_wheel_child_unordered_seam_is_ordered (radius rotation t : ℝ) (i j : ℕ)
    (left right : Triangle) (hr : radius ≠ 0) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hl : left ∈ p3Children (p3WheelTriangle radius rotation i) t)
    (hj : right ∈ p3Children (p3WheelTriangle radius rotation j) t)
    (hs : SameUnorderedSeam left right) : SameOrderedSeam left right := by
  rcases hs with ⟨hk, h | ⟨hb, hc⟩⟩
  · exact ⟨hk, h⟩
  · have hl' := p3_wheel_child_seam_distances radius rotation t i left hl
    have hr' := p3_wheel_child_seam_distances radius rotation t j right hj
    rw [hb, hc] at hl'
    rw [← hk] at hr'
    have he : (if left.kind then radius ^ 2 else (t * radius) ^ 2) =
        (if left.kind then 0 else radius ^ 2) := hl'.1.symm.trans hr'.2
    cases hkind : left.kind with
    | false =>
      simp only [hkind, Bool.false_eq_true, ↓reduceIte] at he
      have he' : t * radius = radius ∨ t * radius = -radius :=
        sq_eq_sq_iff_eq_or_eq_neg.mp he
      rcases he' with he' | he' <;> nlinarith [mul_self_pos.mpr hr]
    | true =>
      simp only [hkind, ↓reduceIte] at he
      have := mul_self_pos.mpr hr
      nlinarith

theorem p3_wheel_first_level_has_unique_unordered_seam_partner (radius rotation t : ℝ)
    (i : ℕ) (hi : i < 10) (hr : radius ≠ 0) (ht₀ : 0 < t) (ht₁ : t < 1)
    (child : Triangle) (hc : child ∈ p3Children (p3WheelTriangle radius rotation i) t) :
    ∃ j partner, j < 10 ∧ i ≠ j ∧
      partner ∈ p3Children (p3WheelTriangle radius rotation j) t ∧ child ≠ partner ∧
      SameUnorderedSeam child partner ∧
      ∀ k other, k < 10 → other ∈ p3Children (p3WheelTriangle radius rotation k) t →
        child ≠ other → SameUnorderedSeam child other → j = k ∧ partner = other := by
  obtain ⟨j, partner, hj, hij, hp, hne, hs, hu⟩ :=
    p3_wheel_first_level_has_unique_seam_partner radius rotation t i hi hr ht₀ ht₁ child hc
  refine ⟨j, partner, hj, hij, hp, hne, ⟨hs.1, Or.inl ⟨hs.2.1, hs.2.2⟩⟩, ?_⟩
  intro k other hk ho hne' hs'
  exact hu k other hk ho hne'
    (p3_wheel_child_unordered_seam_is_ordered radius rotation t i k child other hr ht₀ ht₁ hc ho hs')

theorem p2_wheel_seed_pair_edge_lengths (radius rotation : ℝ) (i : ℕ) :
    squaredDistance (p2WheelTriangle radius rotation i true).a
      (p2WheelTriangle radius rotation i true).b =
    squaredDistance (p2WheelTriangle radius rotation (i + 1) false).a
      (p2WheelTriangle radius rotation i true).b ∧
    squaredDistance (p2WheelTriangle radius rotation i true).a
      (p2WheelTriangle radius rotation i true).c =
    squaredDistance (p2WheelTriangle radius rotation (i + 1) false).a
      (p2WheelTriangle radius rotation i true).c := by
  let axis := (2 * Real.pi * (i : ℝ)) / 5 + rotation
  have he : (2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 5 + rotation =
      axis + 2 * (Real.pi / 5) := by dsimp [axis]; push_cast; ring
  constructor
  · change squaredDistance (wheelRay radius axis) wheelOrigin =
        squaredDistance (wheelRay radius ((2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 5 + rotation))
          wheelOrigin
    simp only [squaredDistance_eq, wheelRay, wheelOrigin]
    nlinarith [Real.sin_sq_add_cos_sq axis,
      Real.sin_sq_add_cos_sq ((2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 5 + rotation)]
  · change squaredDistance (wheelRay radius axis) (wheelRay radius (axis + Real.pi / 5)) =
        squaredDistance (wheelRay radius ((2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 5 + rotation))
          (wheelRay radius (axis + Real.pi / 5))
    rw [he, wheel_ray_chord_squared, wheel_ray_chord_squared]
    have h1 : axis - (axis + Real.pi / 5) = -(Real.pi / 5) := by ring
    have h2 : axis + 2 * (Real.pi / 5) - (axis + Real.pi / 5) = Real.pi / 5 := by ring
    rw [h1, h2, Real.cos_neg]

theorem wheel_origin_middle_determinant (radius a b : ℝ) :
    triangleDeterminant (wheelRay radius a) wheelOrigin (wheelRay radius b) =
      -(radius * radius * Real.sin (b - a)) := by
  rw [Real.sin_sub]
  simp [triangleDeterminant, wheelOrigin, wheelRay]
  ring

theorem p2_wheel_seed_pair_opposite_sides (radius rotation : ℝ) (i : ℕ) (hr : radius ≠ 0) :
    triangleDeterminant (p2WheelTriangle radius rotation i true).a
      (p2WheelTriangle radius rotation i true).b (p2WheelTriangle radius rotation i true).c < 0 ∧
    0 < triangleDeterminant (p2WheelTriangle radius rotation (i + 1) false).a
      (p2WheelTriangle radius rotation i true).b (p2WheelTriangle radius rotation i true).c := by
  let axis := (2 * Real.pi * (i : ℝ)) / 5 + rotation
  have he : (2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 5 + rotation =
      axis + 2 * (Real.pi / 5) := by dsimp [axis]; push_cast; ring
  have hs : 0 < Real.sin (Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hrad : 0 < radius * radius := mul_self_pos.mpr hr
  have h := mul_pos hrad hs
  constructor
  · change triangleDeterminant (wheelRay radius axis) wheelOrigin
      (wheelRay radius (axis + Real.pi / 5)) < 0
    rw [wheel_origin_middle_determinant]
    have heq : axis + Real.pi / 5 - axis = Real.pi / 5 := by ring
    rw [heq]
    linarith
  · change 0 < triangleDeterminant
      (wheelRay radius ((2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 5 + rotation))
      wheelOrigin (wheelRay radius (axis + Real.pi / 5))
    rw [he, wheel_origin_middle_determinant]
    have heq : axis + Real.pi / 5 - (axis + 2 * (Real.pi / 5)) = -(Real.pi / 5) := by ring
    rw [heq, Real.sin_neg]
    linarith

theorem p2_wheel_first_level_visible_pair_survives_seed_halo
    (radius rotation t : ℝ) (target : Box) (i : ℕ) (positive : Bool)
    (visible : Triangle) (p : ℂ) (hr : 0 < radius) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hi : i < 5) (hv : visible ∈ p2Children (p2WheelTriangle radius rotation i positive) t)
    (hp : InBox p (triangleBoundingBox visible)) (htarget : InBox p target) :
    ∃ (j : ℕ) (sign : Bool) (partner : Triangle), j < 5 ∧ visible ≠ partner ∧
      SameUnorderedSeam visible partner ∧
      DescendantAt (prunedChildren (fun tri => p2Children tri t) (ExpandBox target (2 * radius))) 1
        (p2WheelTriangle radius rotation i positive) visible ∧
      DescendantAt (prunedChildren (fun tri => p2Children tri t) (ExpandBox target (2 * radius))) 1
        (p2WheelTriangle radius rotation j sign) partner ∧
      ∀ k otherSign other, k < 5 →
        other ∈ p2Children (p2WheelTriangle radius rotation k otherSign) t →
        visible ≠ other → SameUnorderedSeam visible other →
          j = k ∧ sign = otherSign ∧ partner = other := by
  obtain ⟨j, sign, partner, hj, hm, hne, hs, hu⟩ :=
    p2_wheel_first_level_has_unique_unordered_seam_partner radius rotation t i positive hi
      (ne_of_gt hr) ht₀ ht₁ visible hv
  have hvs : DescendantAt (fun tri => p2Children tri t) 1
      (p2WheelTriangle radius rotation i positive) visible := .next (.zero _) hv
  have hps : DescendantAt (fun tri => p2Children tri t) 1
      (p2WheelTriangle radius rotation j sign) partner := .next (.zero _) hm
  obtain ⟨hv', hp'⟩ := p2_wheel_same_seam_pair_survives_seed_halo radius rotation t
    target 1 i j positive sign visible partner p (le_of_lt hr) (le_of_lt ht₀) (le_of_lt ht₁)
    hvs hps hp htarget hs
  exact ⟨j, sign, partner, hj, hne, hs, hv', hp', hu⟩

theorem p3_wheel_first_level_visible_pair_survives_seed_halo
    (radius rotation t : ℝ) (target : Box) (i : ℕ) (visible : Triangle) (p : ℂ)
    (hr : 0 < radius) (ht₀ : 0 < t) (ht₁ : t < 1) (hi : i < 10)
    (hv : visible ∈ p3Children (p3WheelTriangle radius rotation i) t)
    (hp : InBox p (triangleBoundingBox visible)) (htarget : InBox p target) :
    ∃ (j : ℕ) (partner : Triangle), j < 10 ∧ i ≠ j ∧ visible ≠ partner ∧
      SameUnorderedSeam visible partner ∧
      DescendantAt (prunedChildren (fun tri => p3Children tri t) (ExpandBox target (2 * radius))) 1
        (p3WheelTriangle radius rotation i) visible ∧
      DescendantAt (prunedChildren (fun tri => p3Children tri t) (ExpandBox target (2 * radius))) 1
        (p3WheelTriangle radius rotation j) partner ∧
      ∀ k other, k < 10 → other ∈ p3Children (p3WheelTriangle radius rotation k) t →
        visible ≠ other → SameUnorderedSeam visible other → j = k ∧ partner = other := by
  obtain ⟨j, partner, hj, hij, hm, hne, hs, hu⟩ :=
    p3_wheel_first_level_has_unique_unordered_seam_partner radius rotation t i hi
      (ne_of_gt hr) ht₀ ht₁ visible hv
  have hvs : DescendantAt (fun tri => p3Children tri t) 1
      (p3WheelTriangle radius rotation i) visible := .next (.zero _) hv
  have hps : DescendantAt (fun tri => p3Children tri t) 1
      (p3WheelTriangle radius rotation j) partner := .next (.zero _) hm
  obtain ⟨hv', hp'⟩ := p3_wheel_same_seam_pair_survives_seed_halo radius rotation t
    target 1 i j visible partner p (le_of_lt hr) (le_of_lt ht₀) (le_of_lt ht₁)
    hvs hps hp htarget hs
  exact ⟨j, partner, hj, hij, hne, hs, hv', hp', hu⟩

end Tessella.Proofs
