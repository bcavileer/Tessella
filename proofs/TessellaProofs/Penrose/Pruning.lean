module

public import TessellaProofs.Penrose.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace TessellaProofs

structure Box where
  minX : ℝ
  minY : ℝ
  maxX : ℝ
  maxY : ℝ

def InBox (p : Point) (box : Box) : Prop :=
  box.minX ≤ p.x ∧ p.x ≤ box.maxX ∧
    box.minY ≤ p.y ∧ p.y ≤ box.maxY

def InTriangle (p a b c : Point) : Prop :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    p.x = u * a.x + v * b.x + w * c.x ∧
    p.y = u * a.y + v * b.y + w * c.y

theorem triangle_in_box {p a b c : Point} {box : Box}
    (ha : InBox a box) (hb : InBox b box) (hc : InBox c box)
    (hp : InTriangle p a b c) : InBox p box := by
  rcases ha with ⟨hax₀, hax₁, hay₀, hay₁⟩
  rcases hb with ⟨hbx₀, hbx₁, hby₀, hby₁⟩
  rcases hc with ⟨hcx₀, hcx₁, hcy₀, hcy₁⟩
  rcases hp with ⟨u, v, w, hu, hv, hw, hsum, hpx, hpy⟩
  have hx₀ := congrArg (fun z : ℝ => z * box.minX) hsum
  have hx₁ := congrArg (fun z : ℝ => z * box.maxX) hsum
  have hy₀ := congrArg (fun z : ℝ => z * box.minY) hsum
  have hy₁ := congrArg (fun z : ℝ => z * box.maxY) hsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hax₀),
      mul_nonneg hv (sub_nonneg.mpr hbx₀), mul_nonneg hw (sub_nonneg.mpr hcx₀)]
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hax₁),
      mul_nonneg hv (sub_nonneg.mpr hbx₁), mul_nonneg hw (sub_nonneg.mpr hcx₁)]
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hay₀),
      mul_nonneg hv (sub_nonneg.mpr hby₀), mul_nonneg hw (sub_nonneg.mpr hcy₀)]
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hay₁),
      mul_nonneg hv (sub_nonneg.mpr hby₁), mul_nonneg hw (sub_nonneg.mpr hcy₁)]

theorem lerp_in_box {a b : Point} {box : Box} {t : ℝ}
    (ha : InBox a box) (hb : InBox b box) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    InBox (lerp a b t) box := by
  apply triangle_in_box ha hb hb
  refine ⟨1 - t, t, 0, by linarith, ht₀, le_refl _, by ring, ?_, ?_⟩
  · simp [lerp]
  · simp [lerp]

structure Triangle where
  kind : Bool
  a : Point
  b : Point
  c : Point

def TriangleInBox (tri : Triangle) (box : Box) : Prop :=
  InBox tri.a box ∧ InBox tri.b box ∧ InBox tri.c box

def p2Children (tri : Triangle) (t : ℝ) : List Triangle :=
  if tri.kind = false then
    let q := lerp tri.a tri.b t
    let r := lerp tri.b tri.c t
    [⟨true, r, q, tri.b⟩, ⟨false, q, tri.a, r⟩, ⟨false, tri.c, tri.a, r⟩]
  else
    let p := lerp tri.c tri.a t
    [⟨true, tri.b, p, tri.a⟩, ⟨false, p, tri.c, tri.b⟩]

def p3Children (tri : Triangle) (t : ℝ) : List Triangle :=
  if tri.kind = false then
    let p := lerp tri.a tri.b t
    [⟨false, tri.c, p, tri.b⟩, ⟨true, p, tri.c, tri.a⟩]
  else
    let q := lerp tri.b tri.a t
    let r := lerp tri.b tri.c t
    [⟨true, r, tri.c, tri.a⟩, ⟨true, q, r, tri.b⟩, ⟨false, r, q, tri.a⟩]

theorem p2_children_in_box {tri : Triangle} {box : Box} {t : ℝ}
    (htri : TriangleInBox tri box) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∀ child ∈ p2Children tri t, TriangleInBox child box := by
  rcases htri with ⟨ha, hb, hc⟩
  have hab := lerp_in_box ha hb ht₀ ht₁
  have hbc := lerp_in_box hb hc ht₀ ht₁
  have hca := lerp_in_box hc ha ht₀ ht₁
  cases h : tri.kind <;> simp [p2Children, h, TriangleInBox, ha, hb, hc, hab, hbc, hca]

theorem p3_children_in_box {tri : Triangle} {box : Box} {t : ℝ}
    (htri : TriangleInBox tri box) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∀ child ∈ p3Children tri t, TriangleInBox child box := by
  rcases htri with ⟨ha, hb, hc⟩
  have hab := lerp_in_box ha hb ht₀ ht₁
  have hba := lerp_in_box hb ha ht₀ ht₁
  have hbc := lerp_in_box hb hc ht₀ ht₁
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
theorem prune_triangle_safe {a b c : Point} {box : Box} {target : Point → Prop}
    (ha : InBox a box) (hb : InBox b box) (hc : InBox c box)
    (miss : ∀ p, InBox p box → ¬ target p) :
    ∀ p, InTriangle p a b c → ¬ target p := by
  intro p hp
  exact miss p (triangle_in_box ha hb hc hp)

/-- Descendants of a pruned triangle cannot meet a target disjoint from its box. -/
theorem prune_descendants_safe {step : Triangle → List Triangle} {root child : Triangle}
    {box : Box} {target : Point → Prop} (hroot : TriangleInBox root box)
    (hstep : ∀ parent, TriangleInBox parent box → ∀ next ∈ step parent, TriangleInBox next box)
    (hdesc : Descendant step root child) (miss : ∀ p, InBox p box → ¬ target p) :
    ∀ p, InTriangle p child.a child.b child.c → ¬ target p := by
  obtain ⟨ha, hb, hc⟩ := descendant_in_box hroot hstep hdesc
  exact prune_triangle_safe ha hb hc miss

def BoxesDisjoint (a b : Box) : Prop :=
  a.maxX < b.minX ∨ b.maxX < a.minX ∨
    a.maxY < b.minY ∨ b.maxY < a.minY

theorem disjoint_boxes_no_common_point {a b : Box} (h : BoxesDisjoint a b) :
    ∀ p, InBox p a → ¬ InBox p b := by
  intro p ha hb
  rcases ha with ⟨ha₀, ha₁, ha₂, ha₃⟩
  rcases hb with ⟨hb₀, hb₁, hb₂, hb₃⟩
  rcases h with h | h | h | h <;> linarith

def triangleBoundingBox (tri : Triangle) : Box :=
  ⟨min tri.a.x (min tri.b.x tri.c.x), min tri.a.y (min tri.b.y tri.c.y),
    max tri.a.x (max tri.b.x tri.c.x), max tri.a.y (max tri.b.y tri.c.y)⟩

theorem triangle_in_bounding_box (tri : Triangle) :
    TriangleInBox tri (triangleBoundingBox tri) := by
  simp [TriangleInBox, InBox, triangleBoundingBox, min_le_iff, le_max_iff]

theorem triangle_bounding_box_subset {tri : Triangle} {box : Box}
    (htri : TriangleInBox tri box) {p : Point} (hp : InBox p (triangleBoundingBox tri)) :
    InBox p box := by
  rcases htri with ⟨⟨ha₀, ha₁, ha₂, ha₃⟩, ⟨hb₀, hb₁, hb₂, hb₃⟩, ⟨hc₀, hc₁, hc₂, hc₃⟩⟩
  rcases hp with ⟨hp₀, hp₁, hp₂, hp₃⟩
  change min tri.a.x (min tri.b.x tri.c.x) ≤ p.x at hp₀
  change p.x ≤ max tri.a.x (max tri.b.x tri.c.x) at hp₁
  change min tri.a.y (min tri.b.y tri.c.y) ≤ p.y at hp₂
  change p.y ≤ max tri.a.y (max tri.b.y tri.c.y) at hp₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (le_min ha₀ (le_min hb₀ hc₀)) hp₀
  · exact le_trans hp₁ (max_le ha₁ (max_le hb₁ hc₁))
  · exact le_trans (le_min ha₂ (le_min hb₂ hc₂)) hp₂
  · exact le_trans hp₃ (max_le ha₃ (max_le hb₃ hc₃))

def ValidBox (box : Box) : Prop :=
  box.minX ≤ box.maxX ∧ box.minY ≤ box.maxY

theorem triangle_bounding_box_valid (tri : Triangle) : ValidBox (triangleBoundingBox tri) := by
  obtain ⟨⟨h₀, h₁, h₂, h₃⟩, _, _⟩ := triangle_in_bounding_box tri
  exact ⟨le_trans h₀ h₁, le_trans h₂ h₃⟩

theorem nondisjoint_boxes_have_common_point {a b : Box} (ha : ValidBox a) (hb : ValidBox b)
    (h : ¬ BoxesDisjoint a b) : ∃ p, InBox p a ∧ InBox p b := by
  have h' : b.minX ≤ a.maxX ∧ a.minX ≤ b.maxX ∧ b.minY ≤ a.maxY ∧ a.minY ≤ b.maxY := by
    simpa [BoxesDisjoint, not_or, not_lt] using h
  rcases ha with ⟨hax, hay⟩
  rcases hb with ⟨hbx, hby⟩
  rcases h' with ⟨hx₀, hx₁, hy₀, hy₁⟩
  refine ⟨⟨max a.minX b.minX, max a.minY b.minY⟩, ?_, ?_⟩
  · exact ⟨le_max_left _ _, max_le hax hx₀, le_max_left _ _, max_le hay hy₀⟩
  · exact ⟨le_max_right _ _, max_le hx₁ hbx, le_max_right _ _, max_le hy₁ hby⟩

/-- Exact-real model of retaining children whose bounding boxes meet the target. -/
noncomputable def prunedChildren (step : Triangle → List Triangle) (target : Box)
    (tri : Triangle) : List Triangle := by
  classical
  exact (step tri).filter
    (fun child => decide (¬ BoxesDisjoint (triangleBoundingBox child) target))

theorem target_point_keeps_triangle {tri : Triangle} {target : Box} {p : Point}
    (hp : InTriangle p tri.a tri.b tri.c) (ht : InBox p target) :
    ¬ BoxesDisjoint (triangleBoundingBox tri) target := by
  intro h
  obtain ⟨ha, hb, hc⟩ := triangle_in_bounding_box tri
  exact disjoint_boxes_no_common_point h p (triangle_in_box ha hb hc hp) ht

def ExpandBox (box : Box) (margin : ℝ) : Box :=
  ⟨box.minX - margin, box.minY - margin, box.maxX + margin, box.maxY + margin⟩

/--
If a visible half lies within `margin` of a shared vertex, that vertex—and
therefore its partner half—meets the expanded target.
-/
theorem shared_vertex_in_halo {a b c p : Point} {target : Box} {margin : ℝ}
    (hm : 0 ≤ margin)
    (ha : InBox a ⟨b.x - margin, b.y - margin, b.x + margin, b.y + margin⟩)
    (hc : InBox c ⟨b.x - margin, b.y - margin, b.x + margin, b.y + margin⟩)
    (hp : InTriangle p a b c) (hvisible : InBox p target) :
    InBox b (ExpandBox target margin) := by
  have hb : InBox b ⟨b.x - margin, b.y - margin, b.x + margin, b.y + margin⟩ := by
    simpa [InBox] using hm
  have hnear := triangle_in_box ha hb hc hp
  simp [InBox] at hnear hvisible
  simp [InBox, ExpandBox]
  rcases hnear with ⟨hn₀, hn₁, hn₂, hn₃⟩
  rcases hvisible with ⟨hv₀, hv₁, hv₂, hv₃⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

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

end TessellaProofs
