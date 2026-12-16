module

public import Tessella.Proofs.Core.Geometry.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Tessella.Proofs.Tilings.Penrose.Substitution.Pruning

* **Assurance tier:** Exact model (Mathlib proof).
* **Proof boundary:** Proves properties of the exact mathematical model under standard axioms; does not verify host {name}`Float` pruning or rendering.
-/

@[expose] public section

namespace Tessella.Proofs

structure Triangle where
  kind : Bool
  a : ℂ
  b : ℂ
  c : ℂ

def TriangleInBox (tri : Triangle) (box : Box) : Prop :=
  InBox tri.a box ∧ InBox tri.b box ∧ InBox tri.c box

def p2Children (tri : Triangle) (t : ℝ) : List Triangle :=
  if tri.kind = false then
    let q := lineMap tri.a tri.b t
    let r := lineMap tri.b tri.c t
    [⟨true, r, q, tri.b⟩, ⟨false, q, tri.a, r⟩, ⟨false, tri.c, tri.a, r⟩]
  else
    let p := lineMap tri.c tri.a t
    [⟨true, tri.b, p, tri.a⟩, ⟨false, p, tri.c, tri.b⟩]

def p3Children (tri : Triangle) (t : ℝ) : List Triangle :=
  if tri.kind = false then
    let p := lineMap tri.a tri.b t
    [⟨false, tri.c, p, tri.b⟩, ⟨true, p, tri.c, tri.a⟩]
  else
    let q := lineMap tri.b tri.a t
    let r := lineMap tri.b tri.c t
    [⟨true, r, tri.c, tri.a⟩, ⟨true, q, r, tri.b⟩, ⟨false, r, q, tri.a⟩]

theorem p2_children_in_box {tri : Triangle} {box : Box} {t : ℝ}
    (htri : TriangleInBox tri box) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∀ child ∈ p2Children tri t, TriangleInBox child box := by
  rcases htri with ⟨ha, hb, hc⟩
  have hab := lineMap_in_box ha hb ht₀ ht₁
  have hbc := lineMap_in_box hb hc ht₀ ht₁
  have hca := lineMap_in_box hc ha ht₀ ht₁
  cases h : tri.kind <;> simp [p2Children, h, TriangleInBox, ha, hb, hc, hab, hbc, hca]

theorem p3_children_in_box {tri : Triangle} {box : Box} {t : ℝ}
    (htri : TriangleInBox tri box) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∀ child ∈ p3Children tri t, TriangleInBox child box := by
  rcases htri with ⟨ha, hb, hc⟩
  have hab := lineMap_in_box ha hb ht₀ ht₁
  have hba := lineMap_in_box hb ha ht₀ ht₁
  have hbc := lineMap_in_box hb hc ht₀ ht₁
  cases h : tri.kind <;> simp [p3Children, h, TriangleInBox, ha, hb, hc, hab, hba, hbc]

inductive Descendant (step : Triangle → List Triangle) : Triangle → Triangle → Prop where
  | self (root : Triangle) : Descendant step root root
  | next {root parent child : Triangle} :
      Descendant step root parent → child ∈ step parent → Descendant step root child

theorem descendant_in_box {step : Triangle → List Triangle} {root child : Triangle} {box : Box}
    (hroot : TriangleInBox root box)
    (hstep : ∀ parent, TriangleInBox parent box → ∀ next ∈ step parent, TriangleInBox next box)
    (hdesc : Descendant step root child) : TriangleInBox child box := by
  induction hdesc with
  | self => exact hroot
  | next _ hchild ih => exact hstep _ ih _ hchild

/-- If a target is disjoint from a containing box, it is disjoint from the triangle. -/
theorem prune_triangle_safe {a b c : ℂ} {box : Box} {target : ℂ → Prop}
    (ha : InBox a box) (hb : InBox b box) (hc : InBox c box)
    (miss : ∀ p, InBox p box → ¬ target p) :
    ∀ p, InTriangle p a b c → ¬ target p := by
  intro p hp
  exact miss p (triangle_in_box ha hb hc hp)

/-- Descendants of a pruned triangle cannot meet a target disjoint from its box. -/
theorem prune_descendants_safe {step : Triangle → List Triangle} {root child : Triangle}
    {box : Box} {target : ℂ → Prop} (hroot : TriangleInBox root box)
    (hstep : ∀ parent, TriangleInBox parent box → ∀ next ∈ step parent, TriangleInBox next box)
    (hdesc : Descendant step root child) (miss : ∀ p, InBox p box → ¬ target p) :
    ∀ p, InTriangle p child.a child.b child.c → ¬ target p := by
  obtain ⟨ha, hb, hc⟩ := descendant_in_box hroot hstep hdesc
  exact prune_triangle_safe ha hb hc miss

def triangleBoundingBox (tri : Triangle) : Box :=
  boundingBox tri.a tri.b tri.c

theorem triangle_in_bounding_box (tri : Triangle) :
    TriangleInBox tri (triangleBoundingBox tri) := by
  simp [TriangleInBox, InBox, triangleBoundingBox, boundingBox, min_le_iff, le_max_iff]

theorem triangle_bounding_box_subset {tri : Triangle} {box : Box}
    (htri : TriangleInBox tri box) {p : ℂ} (hp : InBox p (triangleBoundingBox tri)) :
    InBox p box := by
  rcases htri with ⟨⟨ha₀, ha₁, ha₂, ha₃⟩, ⟨hb₀, hb₁, hb₂, hb₃⟩, ⟨hc₀, hc₁, hc₂, hc₃⟩⟩
  rcases hp with ⟨hp₀, hp₁, hp₂, hp₃⟩
  change min tri.a.re (min tri.b.re tri.c.re) ≤ p.re at hp₀
  change p.re ≤ max tri.a.re (max tri.b.re tri.c.re) at hp₁
  change min tri.a.im (min tri.b.im tri.c.im) ≤ p.im at hp₂
  change p.im ≤ max tri.a.im (max tri.b.im tri.c.im) at hp₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (le_min ha₀ (le_min hb₀ hc₀)) hp₀
  · exact le_trans hp₁ (max_le ha₁ (max_le hb₁ hc₁))
  · exact le_trans (le_min ha₂ (le_min hb₂ hc₂)) hp₂
  · exact le_trans hp₃ (max_le ha₃ (max_le hb₃ hc₃))

theorem triangle_bounding_box_valid (tri : Triangle) : ValidBox (triangleBoundingBox tri) := by
  obtain ⟨⟨h₀, h₁, h₂, h₃⟩, _, _⟩ := triangle_in_bounding_box tri
  exact ⟨le_trans h₀ h₁, le_trans h₂ h₃⟩

/-- Exact-real model of retaining children whose bounding boxes meet the target. -/
noncomputable def prunedChildren (step : Triangle → List Triangle) (target : Box)
    (tri : Triangle) : List Triangle := by
  classical
  exact (step tri).filter
    (fun child => decide (¬ BoxesDisjoint (triangleBoundingBox child) target))

theorem target_point_keeps_triangle {tri : Triangle} {target : Box} {p : ℂ}
    (hp : InTriangle p tri.a tri.b tri.c) (ht : InBox p target) :
    ¬ BoxesDisjoint (triangleBoundingBox tri) target := by
  intro h
  obtain ⟨ha, hb, hc⟩ := triangle_in_bounding_box tri
  exact disjoint_boxes_no_common_point h p (triangle_in_box ha hb hc hp) ht

theorem p2_prune_descendants_safe {root child : Triangle} {box target : Box} {t : ℝ}
    (hroot : TriangleInBox root box) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hdesc : Descendant (fun tri => p2Children tri t) root child)
    (miss : BoxesDisjoint box target) :
    ∀ p, InTriangle p child.a child.b child.c → ¬ InBox p target := by
  exact prune_descendants_safe hroot
    (fun _ hp => p2_children_in_box hp ht₀ ht₁) hdesc (disjoint_boxes_no_common_point miss)

theorem p3_prune_descendants_safe {root child : Triangle} {box target : Box} {t : ℝ}
    (hroot : TriangleInBox root box) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hdesc : Descendant (fun tri => p3Children tri t) root child)
    (miss : BoxesDisjoint box target) :
    ∀ p, InTriangle p child.a child.b child.c → ¬ InBox p target := by
  exact prune_descendants_safe hroot
    (fun _ hp => p3_children_in_box hp ht₀ ht₁) hdesc (disjoint_boxes_no_common_point miss)

end Tessella.Proofs
