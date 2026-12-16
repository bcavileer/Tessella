module

public import Tessella.Proofs.Tilings.Penrose.Substitution.Wheel
import Mathlib.Data.List.Flatten


/-!
# Tessella.Proofs.Tilings.Penrose.Substitution.WheelMultiplicity

* **Assurance tier:** Exact model (Mathlib proof).
* **Proof boundary:** Proves properties of the exact mathematical model under standard axioms; does not verify host {name}`Float` pruning or rendering.
-/

@[expose] public section

namespace Tessella.Proofs

def triangleLevels (step : Triangle → List Triangle) (roots : List Triangle) : ℕ → List Triangle
  | 0 => roots
  | n + 1 => (triangleLevels step roots n).flatMap step

theorem mem_triangleLevels (step : Triangle → List Triangle) (roots : List Triangle)
    (n : ℕ) (x : Triangle) :
    x ∈ triangleLevels step roots n ↔ ∃ root ∈ roots, DescendantAt step n root x := by
  induction n generalizing x with
  | zero =>
    simp only [triangleLevels]
    constructor
    · intro hx
      exact ⟨x, hx, DescendantAt.zero x⟩
    · rintro ⟨root, hr, h⟩
      cases h
      exact hr
  | succ n ih =>
    simp only [triangleLevels, List.mem_flatMap]
    constructor
    · rintro ⟨parent, hparent, hx⟩
      obtain ⟨root, hr, hd⟩ := (ih parent).mp hparent
      exact ⟨root, hr, DescendantAt.next hd hx⟩
    · rintro ⟨root, hr, hd⟩
      cases hd with
      | next hparent hx => exact ⟨_, (ih _).mpr ⟨root, hr, hparent⟩, hx⟩

theorem triangle_interior_exists (tri : Triangle) :
    ∃ p, InTriangleInterior p tri.a tri.b tri.c :=
  ⟨_, interior_centroid tri.a tri.b tri.c⟩

theorem triangleLevels_nodup (step : Triangle → List Triangle) (roots : List Triangle)
    (hroot : roots.Nodup)
    (hchildren : ∀ n parent, parent ∈ triangleLevels step roots n → (step parent).Nodup)
    (hdisjoint : ∀ n left right, left ∈ triangleLevels step roots n →
      right ∈ triangleLevels step roots n → left ≠ right → ∀ p,
      InTriangleInterior p left.a left.b left.c →
        InTriangleInterior p right.a right.b right.c → False)
    (hstep : ∀ parent child p, child ∈ step parent →
      InTriangleInterior p child.a child.b child.c → InTriangleInterior p parent.a parent.b parent.c) :
    ∀ n, (triangleLevels step roots n).Nodup := by
  intro n
  induction n with
  | zero => exact hroot
  | succ n ih =>
    simp only [triangleLevels, List.nodup_flatMap]
    refine ⟨hchildren n, ?_⟩
    apply ih.imp_of_mem
    intro left right hl hr hne
    change List.Disjoint (step left) (step right)
    apply List.disjoint_left.mpr
    intro child hcl hcr
    obtain ⟨p, hp⟩ := triangle_interior_exists child
    exact hdisjoint n left right hl hr hne p (hstep left child p hcl hp)
      (hstep right child p hcr hp)

theorem p2_children_nodup (tri : Triangle) (t : ℝ) (htri : TriangleNondegenerate tri) :
    (p2Children tri t).Nodup := by
  cases tri with
  | mk kind a b c =>
    change triangleDeterminant a b c ≠ 0 at htri
    cases kind with
    | false =>
      have hn : lineMap a b t ≠ c := by
        intro he
        have hz : triangleDeterminant a b (lineMap a b t) = 0 := by
          simp [triangleDeterminant, lineMap]; ring
        rw [he] at hz
        exact htri hz
      simpa [p2Children, List.nodup_cons] using hn
    | true => simp [p2Children, List.nodup_cons]

theorem p3_children_nodup (tri : Triangle) (t : ℝ) (htri : TriangleNondegenerate tri) :
    (p3Children tri t).Nodup := by
  cases tri with
  | mk kind a b c =>
    change triangleDeterminant a b c ≠ 0 at htri
    have hab : a ≠ b := by
      intro he
      subst b
      apply htri
      simp [triangleDeterminant]
      ring
    cases kind with
    | false => simp [p3Children, List.nodup_cons]
    | true => simp [p3Children, List.nodup_cons, hab]

def p2WheelIndices : List (ℕ × Bool) :=
  (List.range 5).flatMap (fun i => [(i, false), (i, true)])

theorem p2_wheel_index_bound {k : ℕ × Bool} (hk : k ∈ p2WheelIndices) : k.1 < 5 := by
  obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with he | he <;> subst k <;> simpa using hi

theorem p2_wheel_roots_nodup (radius rotation : ℝ) (hr : radius ≠ 0) :
    (p2WheelIndices.map (fun k => p2WheelTriangle radius rotation k.1 k.2)).Nodup := by
  apply (List.nodup_map_iff_inj_on (by decide : p2WheelIndices.Nodup)).2
  intro k hk l hl heq
  by_contra hne
  have hidx : k.1 ≠ l.1 ∨ k.2 ≠ l.2 := by
    cases k with
    | mk i a =>
      cases l with
      | mk j b =>
        simp only [Prod.mk.injEq, not_and_or] at hne
        exact hne
  obtain ⟨p, hp⟩ := triangle_interior_exists (p2WheelTriangle radius rotation k.1 k.2)
  have hp' : InTriangleInterior p (p2WheelTriangle radius rotation l.1 l.2).a
      (p2WheelTriangle radius rotation l.1 l.2).b
      (p2WheelTriangle radius rotation l.1 l.2).c := by
    rw [← heq]
    exact hp
  exact p2_wheel_pairwise_disjoint radius rotation k.1 l.1 k.2 l.2 hr
    (p2_wheel_index_bound hk) (p2_wheel_index_bound hl) hidx p hp hp'

theorem p3_wheel_roots_nodup (radius rotation : ℝ) (hr : radius ≠ 0) :
    ((List.range 10).map (p3WheelTriangle radius rotation)).Nodup := by
  apply (List.nodup_map_iff_inj_on List.nodup_range).2
  intro i hi j hj heq
  by_contra hne
  obtain ⟨p, hp⟩ := triangle_interior_exists (p3WheelTriangle radius rotation i)
  have hp' : InTriangleInterior p (p3WheelTriangle radius rotation j).a
      (p3WheelTriangle radius rotation j).b (p3WheelTriangle radius rotation j).c := by
    rw [← heq]
    exact hp
  exact p3_wheel_pairwise_disjoint radius rotation i j hr (List.mem_range.mp hi)
    (List.mem_range.mp hj) hne p hp hp'

theorem p3_wheel_levels_nodup (radius rotation : ℝ) (hr : radius ≠ 0) :
    ∀ n, (triangleLevels (fun tri => p3Children tri inverseGoldenRatio)
      ((List.range 10).map (p3WheelTriangle radius rotation)) n).Nodup := by
  apply triangleLevels_nodup _ _ (p3_wheel_roots_nodup radius rotation hr)
  · intro n parent hp
    obtain ⟨root, hroot, hdesc⟩ := (mem_triangleLevels _ _ n parent).mp hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hroot
    apply p3_children_nodup
    exact descendant_nondegenerate (p3_wheel_nondegenerate radius rotation i hr)
      (fun p c hp hc => p3_step_nondegenerate p c inverseGoldenRatio
        inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hp hc) hdesc
  · intro n left right hl hr' hne p hp hq
    obtain ⟨lroot, hlroot, hleft⟩ := (mem_triangleLevels _ _ n left).mp hl
    obtain ⟨rroot, hrroot, hright⟩ := (mem_triangleLevels _ _ n right).mp hr'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hlroot
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hrroot
    exact p3_wheel_patch_disjoint radius rotation i j hr (List.mem_range.mp hi)
      (List.mem_range.mp hj) hleft hright hne p hp hq
  · exact fun parent child p hm h => p3_step_interior parent child p inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hm h

theorem p2_wheel_levels_nodup (radius rotation : ℝ) (hr : radius ≠ 0) :
    ∀ n, (triangleLevels (fun tri => p2Children tri inverseGoldenRatio)
      (p2WheelIndices.map (fun k => p2WheelTriangle radius rotation k.1 k.2)) n).Nodup := by
  apply triangleLevels_nodup _ _ (p2_wheel_roots_nodup radius rotation hr)
  · intro n parent hp
    obtain ⟨root, hroot, hdesc⟩ := (mem_triangleLevels _ _ n parent).mp hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hroot
    apply p2_children_nodup
    exact descendant_nondegenerate (p2_wheel_nondegenerate radius rotation k.1 k.2 hr)
      (fun p c hp hc => p2_step_nondegenerate p c inverseGoldenRatio
        inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hp hc) hdesc
  · intro n left right hl hr' hne p hp hq
    obtain ⟨lroot, hlroot, hleft⟩ := (mem_triangleLevels _ _ n left).mp hl
    obtain ⟨rroot, hrroot, hright⟩ := (mem_triangleLevels _ _ n right).mp hr'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hlroot
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hrroot
    exact p2_wheel_patch_disjoint radius rotation k.1 l.1 k.2 l.2 hr
      (p2_wheel_index_bound hk) (p2_wheel_index_bound hl) hleft hright hne p hp hq
  · exact fun parent child p hm h => p2_step_interior parent child p inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hm h

theorem pruned_triangleLevels_sublist (step : Triangle → List Triangle)
    (roots : List Triangle) (target : Box) :
    ∀ n, (triangleLevels (prunedChildren step target) roots n).Sublist
      (triangleLevels step roots n) := by
  intro n
  induction n with
  | zero => exact List.Sublist.refl roots
  | succ n ih =>
    simp only [triangleLevels]
    have hfilter : ((triangleLevels (prunedChildren step target) roots n).flatMap
        (prunedChildren step target)).Sublist
        ((triangleLevels (prunedChildren step target) roots n).flatMap step) := by
      apply List.Sublist.flatMap_right
      intro a ha
      classical
      exact List.filter_sublist
    exact hfilter.trans (ih.flatMap step)

theorem p2_pruned_wheel_levels_nodup (radius rotation : ℝ) (target : Box) (hr : radius ≠ 0)
    (n : ℕ) :
    (triangleLevels (prunedChildren (fun tri => p2Children tri inverseGoldenRatio) target)
      (p2WheelIndices.map (fun k => p2WheelTriangle radius rotation k.1 k.2)) n).Nodup :=
  (pruned_triangleLevels_sublist _ _ target n).nodup
    (p2_wheel_levels_nodup radius rotation hr n)

theorem p3_pruned_wheel_levels_nodup (radius rotation : ℝ) (target : Box) (hr : radius ≠ 0)
    (n : ℕ) :
    (triangleLevels (prunedChildren (fun tri => p3Children tri inverseGoldenRatio) target)
      ((List.range 10).map (p3WheelTriangle radius rotation)) n).Nodup :=
  (pruned_triangleLevels_sublist _ _ target n).nodup
    (p3_wheel_levels_nodup radius rotation hr n)

end Tessella.Proofs
