module

public import TessellaProofs.WheelSeams
public import TessellaProofs.WheelMultiplicity
public import TessellaProofs.WheelScale
public import TessellaProofs.EdgeInvariant
public import TessellaProofs.WheelCoverage

@[expose] public section

namespace TessellaProofs

inductive P2EdgeType
  | long
  | short
  | kiteSeam
  | dartSeam

abbrev P2TypedEdge := TypedEdge P2EdgeType

def p2TriangleEdge (tri : Triangle) : EdgeSlot → P2TypedEdge
  | .ab =>
      if tri.kind then ⟨.short, tri.a, tri.b⟩ else ⟨.long, tri.a, tri.b⟩
  | .bc =>
      if tri.kind then ⟨.dartSeam, tri.b, tri.c⟩ else ⟨.kiteSeam, tri.b, tri.c⟩
  | .ca =>
      if tri.kind then ⟨.long, tri.c, tri.a⟩ else ⟨.short, tri.c, tri.a⟩

def p2EdgeChildren (edge : P2TypedEdge) (t : ℝ) : List P2TypedEdge :=
  let z := lerp edge.tail edge.head t
  match edge.type with
  | .long => [⟨.long, z, edge.tail⟩, ⟨.dartSeam, z, edge.head⟩]
  | .short => [⟨.long, edge.tail, edge.head⟩]
  | .kiteSeam => [⟨.long, edge.tail, z⟩, ⟨.short, z, edge.head⟩]
  | .dartSeam => [⟨.kiteSeam, edge.head, edge.tail⟩]

theorem p2_parent_edge_child (parent : Triangle) (t : ℝ) (slot : EdgeSlot)
    (edge : P2TypedEdge)
    (he : edge ∈ p2EdgeChildren (p2TriangleEdge parent slot) t) :
    ∃ child childSlot, child ∈ p2Children parent t ∧
      p2TriangleEdge child childSlot = edge := by
  cases parent with
  | mk kind a b c =>
    cases kind with
    | false =>
      cases slot
      · simp only [p2TriangleEdge, p2EdgeChildren, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨⟨false, lerp a b t, a, lerp b c t⟩, .ab,
            by simp [p2Children], rfl⟩
        · exact ⟨⟨true, lerp b c t, lerp a b t, b⟩, .bc,
            by simp [p2Children], rfl⟩
      · simp only [p2TriangleEdge, p2EdgeChildren, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨⟨true, lerp b c t, lerp a b t, b⟩, .ca,
            by simp [p2Children], rfl⟩
        · exact ⟨⟨false, c, a, lerp b c t⟩, .ca,
            by simp [p2Children], rfl⟩
      · simp only [p2TriangleEdge, p2EdgeChildren, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl
        exact ⟨⟨false, c, a, lerp b c t⟩, .ab,
          by simp [p2Children], rfl⟩
    | true =>
      cases slot
      · simp only [p2TriangleEdge, p2EdgeChildren, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl
        exact ⟨⟨true, b, lerp c a t, a⟩, .ca,
          by simp [p2Children], rfl⟩
      · simp only [p2TriangleEdge, p2EdgeChildren, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl
        exact ⟨⟨false, lerp c a t, c, b⟩, .bc,
          by simp [p2Children], rfl⟩
      · simp only [p2TriangleEdge, p2EdgeChildren, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨⟨false, lerp c a t, c, b⟩, .ab,
            by simp [p2Children], rfl⟩
        · exact ⟨⟨true, b, lerp c a t, a⟩, .bc,
            by simp [p2Children], rfl⟩

theorem p2_child_edge_parent_or_sibling (parent child : Triangle) (t : ℝ)
    (hparent : TriangleNondegenerate parent)
    (hc : child ∈ p2Children parent t) (slot : EdgeSlot) :
    (∃ parentSlot, p2TriangleEdge child slot ∈
      p2EdgeChildren (p2TriangleEdge parent parentSlot) t) ∨
    ∃ sibling siblingSlot, sibling ∈ p2Children parent t ∧
      sibling ≠ child ∧ p2TriangleEdge child slot = p2TriangleEdge sibling siblingSlot := by
  cases parent with
  | mk kind a b c =>
    cases kind with
    | false =>
      have hn : lerp a b t ≠ c := by
        intro he
        have hz : triangleDeterminant a b (lerp a b t) = 0 := by
          simp [triangleDeterminant, lerp]
          ring
        rw [he] at hz
        exact hparent hz
      simp only [p2Children, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · cases slot
        · exact Or.inr ⟨⟨false, lerp a b t, a, lerp b c t⟩, .ca,
            by simp [p2Children], by grind, rfl⟩
        · exact Or.inl ⟨.ab, by simp [p2TriangleEdge, p2EdgeChildren]⟩
        · exact Or.inl ⟨.bc, by simp [p2TriangleEdge, p2EdgeChildren]⟩
      · cases slot
        · exact Or.inl ⟨.ab, by simp [p2TriangleEdge, p2EdgeChildren]⟩
        · exact Or.inr ⟨⟨false, c, a, lerp b c t⟩, .bc,
            by simp [p2Children], by intro he; exact hn (congrArg Triangle.a he).symm, rfl⟩
        · exact Or.inr ⟨⟨true, lerp b c t, lerp a b t, b⟩, .ab,
            by simp [p2Children], by grind, rfl⟩
      · cases slot
        · exact Or.inl ⟨.ca, by simp [p2TriangleEdge, p2EdgeChildren]⟩
        · exact Or.inr ⟨⟨false, lerp a b t, a, lerp b c t⟩, .bc,
            by simp [p2Children], by intro he; exact hn (congrArg Triangle.a he), rfl⟩
        · exact Or.inl ⟨.bc, by simp [p2TriangleEdge, p2EdgeChildren]⟩
    | true =>
      simp only [p2Children, Bool.true_eq_false, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · cases slot
        · exact Or.inr ⟨⟨false, lerp c a t, c, b⟩, .ca,
            by simp [p2Children], by grind, rfl⟩
        · exact Or.inl ⟨.ca, by simp [p2TriangleEdge, p2EdgeChildren]⟩
        · exact Or.inl ⟨.ab, by simp [p2TriangleEdge, p2EdgeChildren]⟩
      · cases slot
        · exact Or.inl ⟨.ca, by simp [p2TriangleEdge, p2EdgeChildren]⟩
        · exact Or.inl ⟨.bc, by simp [p2TriangleEdge, p2EdgeChildren]⟩
        · exact Or.inr ⟨⟨true, b, lerp c a t, a⟩, .ab,
            by simp [p2Children], by grind, rfl⟩

theorem p2_seam_edge_read (left right : Triangle) (slot : EdgeSlot)
    (he : p2TriangleEdge left .bc = p2TriangleEdge right slot) :
    slot = .bc ∧ SameOrderedSeam left right := by
  cases left with
  | mk lkind la lb lc =>
    cases right with
    | mk rkind ra rb rc =>
      cases lkind <;> cases rkind <;> cases slot <;>
        simp [p2TriangleEdge, SameOrderedSeam] at he ⊢
      all_goals aesop

noncomputable def p2WheelRoots (radius rotation : ℝ) : List Triangle :=
  p2WheelIndices.map (fun k => p2WheelTriangle radius rotation k.1 k.2)

def P2SeedBoundary (_root : Triangle) (slot : EdgeSlot) : Prop :=
  slot = .ca

def P2BoundaryEdgeAt (radius rotation : ℝ) : ℕ → P2TypedEdge → Prop :=
  BoundaryEdgeAt P2TypedEdge (p2WheelRoots radius rotation) p2TriangleEdge
    (fun edge => p2EdgeChildren edge inverseGoldenRatio) P2SeedBoundary

def P2EdgeOnWheelSegment (radius rotation : ℝ) (edge : P2TypedEdge) : Prop :=
  ∃ root ∈ p2WheelRoots radius rotation, ∃ s₁ s₂ : ℝ,
    0 ≤ s₁ ∧ s₁ ≤ 1 ∧ 0 ≤ s₂ ∧ s₂ ≤ 1 ∧
      edge.tail = lerp root.c root.a s₁ ∧ edge.head = lerp root.c root.a s₂

theorem lerp_zero (a b : Point) : lerp a b 0 = a := by
  cases a; cases b
  simp [lerp]

theorem lerp_one (a b : Point) : lerp a b 1 = b := by
  cases a; cases b
  simp [lerp]

theorem lerp_segment_composition (a b : Point) (s₁ s₂ t : ℝ) :
    lerp (lerp a b s₁) (lerp a b s₂) t =
      lerp a b ((1 - t) * s₁ + t * s₂) := by
  cases a; cases b
  simp [lerp]
  ring_nf
  trivial

theorem p2_edge_children_on_wheel_segment (radius rotation : ℝ)
    (edge child : P2TypedEdge)
    (h : P2EdgeOnWheelSegment radius rotation edge)
    (hc : child ∈ p2EdgeChildren edge inverseGoldenRatio) :
    P2EdgeOnWheelSegment radius rotation child := by
  rcases h with ⟨root, hr, s₁, s₂, hs₁₀, hs₁₁, hs₂₀, hs₂₁, htail, hhead⟩
  let u : ℝ := (1 - inverseGoldenRatio) * s₁ + inverseGoldenRatio * s₂
  have ht₀ := le_of_lt inverse_golden_ratio_range.1
  have ht₁ := le_of_lt inverse_golden_ratio_range.2
  have hu₀ : 0 ≤ u := by positivity
  have hu₁ : u ≤ 1 := by dsimp [u]; nlinarith
  have hz : lerp edge.tail edge.head inverseGoldenRatio = lerp root.c root.a u := by
    rw [htail, hhead, lerp_segment_composition]
  cases edge with
  | mk edgeType tail head =>
    cases edgeType
    · simp only [p2EdgeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨root, hr, u, s₁, hu₀, hu₁, hs₁₀, hs₁₁, hz, htail⟩
      · exact ⟨root, hr, u, s₂, hu₀, hu₁, hs₂₀, hs₂₁, hz, hhead⟩
    · simp only [p2EdgeChildren, List.mem_singleton] at hc
      subst child
      exact ⟨root, hr, s₁, s₂, hs₁₀, hs₁₁, hs₂₀, hs₂₁, htail, hhead⟩
    · simp only [p2EdgeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨root, hr, s₁, u, hs₁₀, hs₁₁, hu₀, hu₁, htail, hz⟩
      · exact ⟨root, hr, u, s₂, hu₀, hu₁, hs₂₀, hs₂₁, hz, hhead⟩
    · simp only [p2EdgeChildren, List.mem_singleton] at hc
      subst child
      exact ⟨root, hr, s₂, s₁, hs₂₀, hs₂₁, hs₁₀, hs₁₁, hhead, htail⟩

theorem p2_boundary_edge_on_wheel_segment (radius rotation : ℝ) (n : ℕ)
    (edge : P2TypedEdge) (h : P2BoundaryEdgeAt radius rotation n edge) :
    P2EdgeOnWheelSegment radius rotation edge := by
  induction h with
  | seed root slot hr hs =>
    subst slot
    refine ⟨root, hr, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    constructor
    · cases root with
      | mk kind a b c =>
        cases kind <;> simp [p2TriangleEdge, lerp_zero]
    · cases root with
      | mk kind a b c =>
        cases kind <;> simp [p2TriangleEdge, lerp_one]
  | child n parentEdge childEdge hp hc ih =>
    exact p2_edge_children_on_wheel_segment radius rotation parentEdge childEdge ih hc

theorem wheel_ray_segment_squared_distance_bound (radius angle delta s : ℝ)
    (hdelta : Real.cos delta = Real.cos (Real.pi / 5)) :
    (Real.cos (Real.pi / 10) * radius) ^ 2 ≤
      squaredDistance (lerp (wheelRay radius (angle + delta)) (wheelRay radius angle) s)
        wheelOrigin := by
  rw [squaredDistance_lerp_left, wheel_ray_squared_distance_origin,
    wheel_ray_squared_distance_origin, wheel_ray_chord_squared]
  have hc := Real.cos_two_mul (Real.pi / 10)
  have he : 2 * (Real.pi / 10) = Real.pi / 5 := by ring
  rw [he] at hc
  have hs := Real.sin_sq_add_cos_sq (Real.pi / 10)
  have hprod : s * (1 - s) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (2 * s - 1)]
  have hr2 : 0 ≤ radius ^ 2 := sq_nonneg radius
  have hsin : 0 ≤ Real.sin (Real.pi / 10) ^ 2 := sq_nonneg _
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hsin) hr2
  have ha : angle + delta - angle = delta := by ring
  rw [ha, hdelta]
  have hcos : 1 - Real.cos (Real.pi / 5) = 2 * Real.sin (Real.pi / 10) ^ 2 := by
    nlinarith
  rw [hcos]
  nlinarith

theorem p2_wheel_outer_segment_point_bound (radius rotation : ℝ) (root : Triangle)
    (hr : root ∈ p2WheelRoots radius rotation) (s : ℝ) :
    (Real.cos (Real.pi / 10) * radius) ^ 2 ≤
      squaredDistance (lerp root.c root.a s) wheelOrigin := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
  let axis : ℝ := (2 * Real.pi * (k.1 : ℝ)) / 5 + rotation
  cases k.2
  · simpa [p2WheelTriangle, axis] using
      wheel_ray_segment_squared_distance_bound radius axis (-(Real.pi / 5)) s
        (by simp [Real.cos_neg])
  · simpa [p2WheelTriangle, axis] using
      wheel_ray_segment_squared_distance_bound radius axis (Real.pi / 5) s rfl

theorem p2_boundary_edge_endpoint_radial_bound (radius rotation : ℝ) (n : ℕ)
    (edge : P2TypedEdge) (h : P2BoundaryEdgeAt radius rotation n edge) :
    (Real.cos (Real.pi / 10) * radius) ^ 2 ≤ squaredDistance edge.tail wheelOrigin ∧
      (Real.cos (Real.pi / 10) * radius) ^ 2 ≤ squaredDistance edge.head wheelOrigin := by
  obtain ⟨root, hr, s₁, s₂, hs₁₀, hs₁₁, hs₂₀, hs₂₁, ht, hh⟩ :=
    p2_boundary_edge_on_wheel_segment radius rotation n edge h
  rw [ht, hh]
  exact ⟨p2_wheel_outer_segment_point_bound radius rotation root hr s₁,
    p2_wheel_outer_segment_point_bound radius rotation root hr s₂⟩

theorem p2_boundary_edge_endpoint_outside_nine_tenths (radius rotation : ℝ) (n : ℕ)
    (edge : P2TypedEdge) (h : P2BoundaryEdgeAt radius rotation n edge) :
    (9 / 10 * radius) ^ 2 ≤ squaredDistance edge.tail wheelOrigin ∧
      (9 / 10 * radius) ^ 2 ≤ squaredDistance edge.head wheelOrigin := by
  have hc := wheel_inradius_factor_exceeds_nine_tenths
  have hcos : 0 ≤ Real.cos (Real.pi / 10) :=
    le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩)
  have hnine : 0 ≤ (9 / 10 : ℝ) := by norm_num
  have hfactor : (9 / 10 : ℝ) ^ 2 ≤ Real.cos (Real.pi / 10) ^ 2 := by
    have h := mul_nonneg (le_of_lt (sub_pos.mpr hc)) (add_nonneg hcos hnine)
    nlinarith
  have hsquare : (9 / 10 * radius) ^ 2 ≤ (Real.cos (Real.pi / 10) * radius) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hfactor (sq_nonneg radius)
    nlinarith
  obtain ⟨ht, hh⟩ := p2_boundary_edge_endpoint_radial_bound radius rotation n edge h
  exact ⟨hsquare.trans ht, hsquare.trans hh⟩

theorem p2_wheel_base_edges_compatible (radius rotation : ℝ) (hr : radius ≠ 0) :
    AllEdgesCompatible P2TypedEdge (fun tri => p2Children tri inverseGoldenRatio)
      (p2WheelRoots radius rotation) p2TriangleEdge
      (fun edge => p2EdgeChildren edge inverseGoldenRatio) P2SeedBoundary 0 := by
  intro tri htri slot
  change tri ∈ p2WheelRoots radius rotation at htri
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp htri
  have hi := p2_wheel_index_bound hk
  cases slot
  · let other := p2WheelTriangle radius rotation k.1 (!k.2)
    have hother : other ∈ p2WheelRoots radius rotation := by
      apply List.mem_map.mpr
      exact ⟨(k.1, !k.2), List.mem_flatMap.mpr
        ⟨k.1, List.mem_range.mpr hi, by cases k.2 <;> simp⟩, rfl⟩
    have hne : other ≠ p2WheelTriangle radius rotation k.1 k.2 := by
      intro heq
      obtain ⟨p, hp⟩ := triangle_interior_exists other
      have hp' : InTriangleInterior p (p2WheelTriangle radius rotation k.1 k.2).a
          (p2WheelTriangle radius rotation k.1 k.2).b
          (p2WheelTriangle radius rotation k.1 k.2).c := by
        rw [← heq]
        exact hp
      exact p2_wheel_pairwise_disjoint radius rotation k.1 k.1 (!k.2) k.2 hr hi hi
        (by right; cases k.2 <;> decide) p hp hp'
    refine Or.inl ⟨other, .ab, hother, hne, ?_⟩
    cases k.2 <;> rfl
  · obtain ⟨j, sign, hj, _, hne, hs⟩ :=
      p2_wheel_seed_has_distinct_seam_partner radius rotation k.1 k.2 hi hr
    let other := p2WheelTriangle radius rotation j sign
    have hother : other ∈ p2WheelRoots radius rotation := by
      apply List.mem_map.mpr
      exact ⟨(j, sign), List.mem_flatMap.mpr
        ⟨j, List.mem_range.mpr hj, by simp⟩, rfl⟩
    refine Or.inl ⟨other, .bc, hother, hne.symm, ?_⟩
    have hlkind : (p2WheelTriangle radius rotation k.1 k.2).kind = false := by
      simp [p2WheelTriangle]
    have hrkind : other.kind = false := by
      simp [other, p2WheelTriangle]
    simp [p2TriangleEdge, hlkind, hrkind, other, hs.2.1, hs.2.2]
  · exact Or.inr (BoundaryEdgeAt.seed _ _ (by
      exact List.mem_map.mpr ⟨k, hk, rfl⟩) rfl)

theorem p2_wheel_levels_all_edges_compatible (radius rotation : ℝ) (hr : radius ≠ 0) :
    ∀ n, AllEdgesCompatible P2TypedEdge (fun tri => p2Children tri inverseGoldenRatio)
      (p2WheelRoots radius rotation) p2TriangleEdge
      (fun edge => p2EdgeChildren edge inverseGoldenRatio) P2SeedBoundary n := by
  apply all_edges_compatible_induction
  · exact p2_wheel_base_edges_compatible radius rotation hr
  · intro n parent hp
    obtain ⟨root, hroot, hd⟩ := (mem_triangleLevels _ _ n parent).mp hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hroot
    exact descendant_nondegenerate (p2_wheel_nondegenerate radius rotation k.1 k.2 hr)
      (fun p c hn hc => p2_step_nondegenerate p c inverseGoldenRatio
        inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hn hc) hd
  · exact fun parent child hn hc =>
      p2_child_edge_parent_or_sibling parent child inverseGoldenRatio
        hn hc
  · exact fun parent slot edge he =>
      p2_parent_edge_child parent inverseGoldenRatio slot edge he
  · intro n left right hl hr' hne leftChild rightChild hlc hrc
    obtain ⟨lroot, hlroot, hleft⟩ := (mem_triangleLevels _ _ n left).mp hl
    obtain ⟨rroot, hrroot, hright⟩ := (mem_triangleLevels _ _ n right).mp hr'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hlroot
    obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hrroot
    apply p2_children_of_disjoint_parents_ne _ _ _ _ inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hlc hrc
    exact p2_wheel_patch_disjoint radius rotation k.1 l.1 k.2 l.2 hr
      (p2_wheel_index_bound hk) (p2_wheel_index_bound hl') hleft hright hne

theorem p2_wheel_interior_seam_has_partner (radius rotation : ℝ)
    (hr : radius ≠ 0) (n : ℕ) (tri : Triangle)
    (htri : tri ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n)
    (hboundary : ¬ P2BoundaryEdgeAt radius rotation n (p2TriangleEdge tri .bc)) :
    ∃ partner, partner ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n ∧ partner ≠ tri ∧ SameOrderedSeam tri partner := by
  rcases p2_wheel_levels_all_edges_compatible radius rotation hr n tri htri .bc with
      hpartner | hbound
  · obtain ⟨partner, slot, hp, hne, heq⟩ := hpartner
    obtain ⟨rfl, hs⟩ := p2_seam_edge_read tri partner slot heq
    exact ⟨partner, hp, hne, hs⟩
  · exact (hboundary hbound).elim

theorem p2_wheel_level_triangle_nondegenerate (radius rotation : ℝ)
    (hr : radius ≠ 0) (n : ℕ) (tri : Triangle)
    (htri : tri ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n) : TriangleNondegenerate tri := by
  obtain ⟨root, hroot, hd⟩ := (mem_triangleLevels _ _ n tri).mp htri
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hroot
  exact descendant_nondegenerate (p2_wheel_nondegenerate radius rotation k.1 k.2 hr)
    (fun p c hn hc => p2_step_nondegenerate p c inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hn hc) hd

theorem p2_wheel_level_pair_disjoint (radius rotation : ℝ)
    (hr : radius ≠ 0) (n : ℕ) (left right : Triangle)
    (hl : left ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n)
    (hright : right ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n)
    (hne : left ≠ right) :
    ∀ p, InTriangleInterior p left.a left.b left.c →
      InTriangleInterior p right.a right.b right.c → False := by
  obtain ⟨lroot, hlroot, hleft⟩ := (mem_triangleLevels _ _ n left).mp hl
  obtain ⟨rroot, hrroot, hright⟩ := (mem_triangleLevels _ _ n right).mp hright
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hlroot
  obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hrroot
  exact p2_wheel_patch_disjoint radius rotation k.1 l.1 k.2 l.2 hr
    (p2_wheel_index_bound hk) (p2_wheel_index_bound hl') hleft hright hne

theorem p2_wheel_partner_opposite_sides (radius rotation : ℝ)
    (hr : radius ≠ 0) (n : ℕ) (left right : Triangle)
    (hl : left ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n)
    (hright : right ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n)
    (hne : left ≠ right) (hs : SameOrderedSeam left right) :
    triangleDeterminant left.a left.b left.c *
      triangleDeterminant right.a left.b left.c < 0 := by
  let tris := triangleLevels (fun x => p2Children x inverseGoldenRatio)
    (p2WheelRoots radius rotation) n
  exact ordered_seam_partner_opposite_sides tris
    (fun x hx => p2_wheel_level_triangle_nondegenerate radius rotation hr n x hx)
    (fun l r hl hright hne =>
      p2_wheel_level_pair_disjoint radius rotation hr n l r hl hright hne)
    left right hl hright hne hs.2

theorem p2_wheel_seam_at_most_two (radius rotation : ℝ)
    (hr : radius ≠ 0) (n : ℕ) (tri partner other : Triangle)
    (htri : tri ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n)
    (hpartner : partner ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n)
    (hother : other ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n)
    (hne : tri ≠ partner) (hs : SameOrderedSeam tri partner)
    (ho : SameSeamSegment tri other) :
    other = tri ∨ other = partner := by
  let tris := triangleLevels (fun x => p2Children x inverseGoldenRatio)
    (p2WheelRoots radius rotation) n
  exact seam_at_most_two_of_pairwise_disjoint tris
    (fun x hx => p2_wheel_level_triangle_nondegenerate radius rotation hr n x hx)
    (fun l r hl hright hne =>
      p2_wheel_level_pair_disjoint radius rotation hr n l r hl hright hne)
    tri partner other htri hpartner hother hne hs.2 ho

theorem p2_wheel_interior_disk_seam_has_partner (radius rotation : ℝ)
    (hr : radius ≠ 0) (n : ℕ) (tri : Triangle) (p : Point)
    (htri : tri ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n)
    (hp : p = tri.b ∨ p = tri.c)
    (hinside : squaredDistance p wheelOrigin < (9 / 10 * radius) ^ 2) :
    ∃ partner, partner ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n ∧ partner ≠ tri ∧ SameOrderedSeam tri partner := by
  apply p2_wheel_interior_seam_has_partner radius rotation hr n tri htri
  intro hboundary
  obtain ⟨hb, hc⟩ :=
    p2_boundary_edge_endpoint_outside_nine_tenths radius rotation n
      (p2TriangleEdge tri .bc) hboundary
  cases hp with
  | inl hp =>
    subst p
    have hb' : (9 / 10 * radius) ^ 2 ≤ squaredDistance tri.b wheelOrigin := by
      cases hkind : tri.kind <;> simpa [p2TriangleEdge, hkind] using hb
    exact (not_lt_of_ge hb') hinside
  | inr hp =>
    subst p
    have hc' : (9 / 10 * radius) ^ 2 ≤ squaredDistance tri.c wheelOrigin := by
      cases hkind : tri.kind <;> simpa [p2TriangleEdge, hkind] using hc
    exact (not_lt_of_ge hc') hinside

theorem p2_wheel_closed_disk_seam_has_partner (radius rotation : ℝ)
    (hr : radius ≠ 0) (n : ℕ) (tri : Triangle) (p : Point)
    (htri : tri ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n)
    (hp : p = tri.b ∨ p = tri.c)
    (hinside : squaredDistance p wheelOrigin ≤ (9 / 10 * radius) ^ 2) :
    ∃ partner, partner ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n ∧ partner ≠ tri ∧ SameOrderedSeam tri partner := by
  apply p2_wheel_interior_seam_has_partner radius rotation hr n tri htri
  intro hboundary
  have hradial :=
    p2_boundary_edge_endpoint_radial_bound radius rotation n
      (p2TriangleEdge tri .bc) hboundary
  have hfactor := wheel_inradius_factor_exceeds_nine_tenths
  have hnine : 0 ≤ (9 / 10 : ℝ) := by norm_num
  have hcos : 0 ≤ Real.cos (Real.pi / 10) :=
    le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩)
  have hstrict : (9 / 10 * radius) ^ 2 <
      (Real.cos (Real.pi / 10) * radius) ^ 2 := by
    have hsq : (9 / 10 : ℝ) ^ 2 < Real.cos (Real.pi / 10) ^ 2 := by
      have hsum : 0 < Real.cos (Real.pi / 10) + 9 / 10 :=
        add_pos_of_nonneg_of_pos hcos (by norm_num)
      have h := mul_pos (sub_pos.mpr hfactor) hsum
      nlinarith
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · have hr2 : 0 < radius ^ 2 := sq_pos_of_ne_zero (ne_of_lt hrneg)
      nlinarith [mul_lt_mul_of_pos_right hsq hr2]
    · have hr2 : 0 < radius ^ 2 := sq_pos_of_pos hrpos
      nlinarith [mul_lt_mul_of_pos_right hsq hr2]
  obtain ⟨hb, hc⟩ := hradial
  cases hp with
  | inl hp =>
    subst p
    have hb' : (Real.cos (Real.pi / 10) * radius) ^ 2 ≤
        squaredDistance tri.b wheelOrigin := by
      cases hkind : tri.kind <;> simpa [p2TriangleEdge, hkind] using hb
    exact (lt_of_le_of_lt hinside (lt_of_lt_of_le hstrict hb')).false
  | inr hp =>
    subst p
    have hc' : (Real.cos (Real.pi / 10) * radius) ^ 2 ≤
        squaredDistance tri.c wheelOrigin := by
      cases hkind : tri.kind <;> simpa [p2TriangleEdge, hkind] using hc
    exact (lt_of_le_of_lt hinside (lt_of_lt_of_le hstrict hc')).false

theorem p2_wheel_interior_disk_has_unique_partner (radius rotation : ℝ)
    (hr : radius ≠ 0) (n : ℕ) (tri : Triangle) (p : Point)
    (htri : tri ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n)
    (hp : p = tri.b ∨ p = tri.c)
    (hinside : squaredDistance p wheelOrigin ≤ (9 / 10 * radius) ^ 2) :
    ∃ partner, partner ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
      (p2WheelRoots radius rotation) n ∧ partner ≠ tri ∧
      SameOrderedSeam tri partner ∧
      ∀ other ∈ triangleLevels (fun x => p2Children x inverseGoldenRatio)
        (p2WheelRoots radius rotation) n,
          SameSeamSegment tri other → other = tri ∨ other = partner := by
  obtain ⟨partner, hp, hne, hs⟩ :=
    p2_wheel_closed_disk_seam_has_partner radius rotation hr n tri p htri hp hinside
  exact ⟨partner, hp, hne, hs, fun other ho hseg =>
    p2_wheel_seam_at_most_two radius rotation hr n tri partner other
      htri hp ho hne.symm hs hseg⟩

theorem p2_kept_half_has_exactly_one_retained_partner
    (edge rotation : ℝ) (bounds padded : Box) (n : ℕ) (visible : Triangle)
    (hedge : 0 < edge) (htarget : ValidBox bounds)
    (hpadded : padded = ExpandBox bounds (3 * edge))
    (hcorner00 : padded.minX ^ 2 + padded.minY ^ 2 ≤
      (9 / 10 * (edge * goldenRatio ^ n)) ^ 2)
    (hcorner01 : padded.minX ^ 2 + padded.maxY ^ 2 ≤
      (9 / 10 * (edge * goldenRatio ^ n)) ^ 2)
    (hcorner10 : padded.maxX ^ 2 + padded.minY ^ 2 ≤
      (9 / 10 * (edge * goldenRatio ^ n)) ^ 2)
    (hcorner11 : padded.maxX ^ 2 + padded.maxY ^ 2 ≤
      (9 / 10 * (edge * goldenRatio ^ n)) ^ 2)
    (hvisible : visible ∈ triangleLevels
      (prunedChildren (fun x => p2Children x inverseGoldenRatio) padded)
      (p2WheelRoots (edge * goldenRatio ^ n) rotation) n)
    (hmeet : ¬ BoxesDisjoint (triangleBoundingBox visible) bounds) :
    ∃ partner, (partner ∈ triangleLevels
      (prunedChildren (fun x => p2Children x inverseGoldenRatio) padded)
      (p2WheelRoots (edge * goldenRatio ^ n) rotation) n ∧
      partner ≠ visible ∧ visible.kind = partner.kind ∧
      SameOrderedSeam visible partner ∧
      ∀ other, other ∈ triangleLevels
        (prunedChildren (fun x => p2Children x inverseGoldenRatio) padded)
        (p2WheelRoots (edge * goldenRatio ^ n) rotation) n →
        SameSeamSegment visible other → other = visible ∨ other = partner) ∧
      (triangleLevels
        (prunedChildren (fun x => p2Children x inverseGoldenRatio) padded)
        (p2WheelRoots (edge * goldenRatio ^ n) rotation) n).Nodup := by
  classical
  let radius := edge * goldenRatio ^ n
  let step := fun tri : Triangle => p2Children tri inverseGoldenRatio
  have hradius : radius ≠ 0 :=
    ne_of_gt (mul_pos hedge (pow_pos (lt_trans zero_lt_one golden_ratio_properties.1) n))
  obtain ⟨point, hpbox, hbounds⟩ := nondisjoint_boxes_have_common_point
    (triangle_bounding_box_valid visible) htarget hmeet
  have hfullList := pruned_triangleLevels_sublist step (p2WheelRoots radius rotation) padded n
  have hvfull : visible ∈ triangleLevels step (p2WheelRoots radius rotation) n :=
    hfullList.mem hvisible
  have hvshape : P2ScaleShape visible edge inverseGoldenRatio := by
    obtain ⟨root, hroot, hvdesc⟩ := (mem_triangleLevels step _ n visible).mp hvfull
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hroot
    have hshape := p2_descendant_scale_shape _ _ n visible
      (p2_wheel_seed_scale_shape radius rotation k.1 k.2) hvdesc
    simpa [radius, wheel_final_scale] using hshape
  obtain ⟨ha, hc⟩ := p2_scale_shape_seam_distance_bound visible edge hvshape
  have hca : squaredDistance visible.c visible.a ≤ (2 * edge) ^ 2 := by
    cases hkind : visible.kind <;> simp only [P2ScaleShape, hkind, ↓reduceIte] at hvshape
    · rcases hvshape with ⟨_, _, hac⟩
      rw [squaredDistance_symmetric, hac]
      have ht : inverseGoldenRatio ^ 2 ≤ 1 := by
        nlinarith [inverse_golden_ratio_range.1, inverse_golden_ratio_range.2,
          sq_nonneg (1 - inverseGoldenRatio)]
      have hs := mul_le_mul_of_nonneg_right ht (sq_nonneg edge)
      nlinarith
    · rcases hvshape with ⟨_, _, hac⟩
      rw [squaredDistance_symmetric, hac]
      nlinarith [sq_nonneg edge]
  have hbc : TriangleInBox visible
      ⟨visible.b.x - 2 * edge, visible.b.y - 2 * edge,
        visible.b.x + 2 * edge, visible.b.y + 2 * edge⟩ := by
    have hmargin : 0 ≤ 2 * edge := by linarith
    refine ⟨squaredDistance_in_vertex_box _ _ _ hmargin ha, ?_,
      squaredDistance_in_vertex_box _ _ _ hmargin hc⟩
    simp [InBox]
    linarith
  have hpnear := triangle_bounding_box_subset hbc hpbox
  have hbPadded : InBox visible.b padded := by
    simp only [hpadded, InBox, ExpandBox]
    simp only [InBox] at hpnear hbounds
    rcases hpnear with ⟨p0, p1, p2, p3⟩
    rcases hbounds with ⟨q0, q1, q2, q3⟩
    exact ⟨by nlinarith [hedge], by nlinarith [hedge], by nlinarith [hedge],
      by nlinarith [hedge]⟩
  have hcPadded : InBox visible.c padded := by
    have hmargin : 0 ≤ 2 * edge := by linarith
    have hcbox : TriangleInBox visible
        ⟨visible.c.x - 2 * edge, visible.c.y - 2 * edge,
          visible.c.x + 2 * edge, visible.c.y + 2 * edge⟩ := by
      refine ⟨squaredDistance_in_vertex_box visible.a visible.c (2 * edge) hmargin
        (by rwa [squaredDistance_symmetric] at hca),
        squaredDistance_in_vertex_box visible.b visible.c (2 * edge) hmargin
        (by rwa [squaredDistance_symmetric] at hc), ?_⟩
      simp [InBox]
      linarith
    have hpnear' := triangle_bounding_box_subset hcbox hpbox
    simp only [hpadded, InBox, ExpandBox]
    simp only [InBox] at hpnear' hbounds
    rcases hpnear' with ⟨p0, p1, p2, p3⟩
    rcases hbounds with ⟨q0, q1, q2, q3⟩
    exact ⟨by nlinarith [hedge], by nlinarith [hedge], by nlinarith [hedge],
      by nlinarith [hedge]⟩
  have hbDisk : squaredDistance visible.b wheelOrigin ≤ (9 / 10 * radius) ^ 2 := by
    have h := box_in_disk_of_corners padded visible.b (9 / 10 * radius) hbPadded
      (by simpa [radius] using hcorner00) (by simpa [radius] using hcorner01)
      (by simpa [radius] using hcorner10) (by simpa [radius] using hcorner11)
    simpa [squaredDistance, wheelOrigin] using h
  obtain ⟨partner, hpfull, hpne, hs, hunique⟩ :=
    p2_wheel_interior_disk_has_unique_partner radius rotation hradius n visible visible.b
      hvfull (Or.inl rfl) hbDisk
  obtain ⟨rootP, hrootP, hvdesc⟩ := (mem_triangleLevels step _ n visible).mp hvfull
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrootP
  obtain ⟨otherRoot, hotherRoot, hpdesc⟩ := (mem_triangleLevels step _ n partner).mp hpfull
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hotherRoot
  have hs' : SameUnorderedSeam visible partner := ⟨hs.1, Or.inl hs.2⟩
  obtain ⟨hretainVisible, hretainPartner⟩ :=
    p2_wheel_same_seam_pair_survives_three_edge_halo edge rotation bounds n i.1 j.1
      i.2 j.2 visible partner (le_of_lt hedge) htarget hvdesc hpdesc hmeet hs'
  have hpartnerMem : partner ∈ triangleLevels
      (prunedChildren (fun x => p2Children x inverseGoldenRatio) padded)
      (p2WheelRoots (edge * goldenRatio ^ n) rotation) n := by
    apply (mem_triangleLevels _ _ n partner).mpr
    exact ⟨p2WheelTriangle radius rotation j.1 j.2, by
      apply List.mem_map.mpr
      exact ⟨j, hj, rfl⟩, by simpa [hpadded, step] using hretainPartner⟩
  have hvisibleMem : visible ∈ triangleLevels
      (prunedChildren (fun x => p2Children x inverseGoldenRatio) padded)
      (p2WheelRoots (edge * goldenRatio ^ n) rotation) n := hvisible
  have hnodup : (triangleLevels
      (prunedChildren (fun x => p2Children x inverseGoldenRatio) padded)
      (p2WheelRoots (edge * goldenRatio ^ n) rotation) n).Nodup :=
    p2_pruned_wheel_levels_nodup (edge * goldenRatio ^ n) rotation padded hradius n
  refine ⟨partner, ?_, hnodup⟩
  refine ⟨hpartnerMem, hpne, hs.1, hs, ?_⟩
  intro other ho hseg
  exact hunique other (hfullList.mem ho) hseg

end TessellaProofs
