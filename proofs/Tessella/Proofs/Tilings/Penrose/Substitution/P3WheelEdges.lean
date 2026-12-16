module

public import Tessella.Proofs.Tilings.Penrose.Substitution.WheelEdges

/-!
# Penrose P3 edge grammar and arbitrary-depth pairing

Extends P3 pairing beyond the first subdivision level to every finite depth {lit}`n`
using the generic {lit}`EdgeInvariant` induction with four typed edges:
{lit}`splitEdge`, {lit}`plainEdge`, {lit}`acuteSeam`, and {lit}`gnomonSeam`.
-/

public section

namespace Tessella.Proofs

inductive P3EdgeType
  | splitEdge
  | plainEdge
  | acuteSeam
  | gnomonSeam

abbrev P3TypedEdge := TypedEdge P3EdgeType

@[expose] def p3TriangleEdge (tri : Triangle) : EdgeSlot → P3TypedEdge
  | .ab =>
      if tri.kind then ⟨.splitEdge, tri.b, tri.a⟩ else ⟨.splitEdge, tri.a, tri.b⟩
  | .bc =>
      if tri.kind then ⟨.gnomonSeam, tri.b, tri.c⟩ else ⟨.acuteSeam, tri.b, tri.c⟩
  | .ca =>
      ⟨.plainEdge, tri.c, tri.a⟩

@[expose] def p3EdgeChildren (edge : P3TypedEdge) (t : ℝ) : List P3TypedEdge :=
  let z := lineMap edge.tail edge.head t
  match edge.type with
  | .splitEdge => [⟨.acuteSeam, z, edge.head⟩, ⟨.plainEdge, edge.tail, z⟩]
  | .plainEdge => [⟨.gnomonSeam, edge.tail, edge.head⟩]
  | .acuteSeam => [⟨.plainEdge, edge.tail, edge.head⟩]
  | .gnomonSeam => [⟨.splitEdge, edge.head, z⟩, ⟨.gnomonSeam, z, edge.tail⟩]

theorem p3_parent_edge_child (parent : Triangle) (t : ℝ) (slot : EdgeSlot)
    (edge : P3TypedEdge)
    (he : edge ∈ p3EdgeChildren (p3TriangleEdge parent slot) t) :
    ∃ child childSlot, child ∈ p3Children parent t ∧
      p3TriangleEdge child childSlot = edge := by
  cases parent with
  | mk kind a b c =>
    cases kind with
    | false =>
      cases slot
      · simp only [p3TriangleEdge, p3EdgeChildren, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨⟨false, c, lineMap a b t, b⟩, .bc, by simp [p3Children], rfl⟩
        · exact ⟨⟨true, lineMap a b t, c, a⟩, .ca, by simp [p3Children], rfl⟩
      · simp only [p3TriangleEdge, p3EdgeChildren, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton] at he
        subst edge
        exact ⟨⟨false, c, lineMap a b t, b⟩, .ca, by simp [p3Children], rfl⟩
      · simp only [p3TriangleEdge, p3EdgeChildren, List.mem_singleton] at he
        subst edge
        exact ⟨⟨true, lineMap a b t, c, a⟩, .bc, by simp [p3Children], rfl⟩
    | true =>
      cases slot
      · simp only [p3TriangleEdge, p3EdgeChildren, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨⟨false, lineMap b c t, lineMap b a t, a⟩, .bc, by simp [p3Children], rfl⟩
        · exact ⟨⟨true, lineMap b a t, lineMap b c t, b⟩, .ca, by simp [p3Children], rfl⟩
      · simp only [p3TriangleEdge, p3EdgeChildren, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨⟨true, lineMap b c t, c, a⟩, .ab, by simp [p3Children], rfl⟩
        · exact ⟨⟨true, lineMap b a t, lineMap b c t, b⟩, .bc, by simp [p3Children], rfl⟩
      · simp only [p3TriangleEdge, p3EdgeChildren, List.mem_singleton] at he
        subst edge
        exact ⟨⟨true, lineMap b c t, c, a⟩, .bc, by simp [p3Children], rfl⟩

theorem p3_child_edge_parent_or_sibling (parent child : Triangle) (t : ℝ)
    (hparent : TriangleNondegenerate parent)
    (hc : child ∈ p3Children parent t) (slot : EdgeSlot) :
    (∃ parentSlot, p3TriangleEdge child slot ∈
      p3EdgeChildren (p3TriangleEdge parent parentSlot) t) ∨
    ∃ sibling siblingSlot, sibling ∈ p3Children parent t ∧
      sibling ≠ child ∧ p3TriangleEdge child slot = p3TriangleEdge sibling siblingSlot := by
  cases parent with
  | mk kind a b c =>
    cases kind with
    | false =>
      simp only [p3Children, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · cases slot
        · exact Or.inr ⟨⟨true, lineMap a b t, c, a⟩, .ab,
            by simp [p3Children], by simp, rfl⟩
        · exact Or.inl ⟨.ab, by simp [p3TriangleEdge, p3EdgeChildren]⟩
        · exact Or.inl ⟨.bc, by simp [p3TriangleEdge, p3EdgeChildren]⟩
      · cases slot
        · exact Or.inr ⟨⟨false, c, lineMap a b t, b⟩, .ab,
            by simp [p3Children], by simp, rfl⟩
        · exact Or.inl ⟨.ca, by simp [p3TriangleEdge, p3EdgeChildren]⟩
        · exact Or.inl ⟨.ab, by simp [p3TriangleEdge, p3EdgeChildren]⟩
    | true =>
      simp only [p3Children, Bool.true_eq_false, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · cases slot
        · exact Or.inl ⟨.bc, by simp [p3TriangleEdge, p3EdgeChildren]⟩
        · exact Or.inl ⟨.ca, by simp [p3TriangleEdge, p3EdgeChildren]⟩
        · exact Or.inr ⟨⟨false, lineMap b c t, lineMap b a t, a⟩, .ca,
            by simp [p3Children], by simp, rfl⟩
      · cases slot
        · exact Or.inr ⟨⟨false, lineMap b c t, lineMap b a t, a⟩, .ab,
            by simp [p3Children], by simp, rfl⟩
        · exact Or.inl ⟨.bc, by simp [p3TriangleEdge, p3EdgeChildren]⟩
        · exact Or.inl ⟨.ab, by simp [p3TriangleEdge, p3EdgeChildren]⟩
      · cases slot
        · exact Or.inr ⟨⟨true, lineMap b a t, lineMap b c t, b⟩, .ab,
            by simp [p3Children], by simp, rfl⟩
        · exact Or.inl ⟨.ab, by simp [p3TriangleEdge, p3EdgeChildren]⟩
        · exact Or.inr ⟨⟨true, lineMap b c t, c, a⟩, .ca,
            by simp [p3Children], by simp, rfl⟩

theorem p3_seam_edge_read (left right : Triangle) (slot : EdgeSlot)
    (he : p3TriangleEdge left .bc = p3TriangleEdge right slot) :
    slot = .bc ∧ SameOrderedSeam left right := by
  cases left with
  | mk lkind la lb lc =>
    cases right with
    | mk rkind ra rb rc =>
      cases lkind <;> cases rkind <;> cases slot <;>
        simp [p3TriangleEdge, SameOrderedSeam] at he ⊢
      all_goals aesop

@[expose] noncomputable def p3WheelRoots (radius rotation : ℝ) : List Triangle :=
  (List.range 10).map (p3WheelTriangle radius rotation)

@[expose] def P3SeedBoundary (_root : Triangle) (slot : EdgeSlot) : Prop :=
  slot = .bc

@[expose] def P3BoundaryEdgeAt (radius rotation : ℝ) : ℕ → P3TypedEdge → Prop :=
  BoundaryEdgeAt P3TypedEdge (p3WheelRoots radius rotation) p3TriangleEdge
    (fun edge => p3EdgeChildren edge inverseGoldenRatio) P3SeedBoundary

@[expose] def P3EdgeOnWheelSegment (radius rotation : ℝ) (edge : P3TypedEdge) : Prop :=
  ∃ root ∈ p3WheelRoots radius rotation, ∃ s₁ s₂ : ℝ,
    0 ≤ s₁ ∧ s₁ ≤ 1 ∧ 0 ≤ s₂ ∧ s₂ ≤ 1 ∧
      edge.tail = lineMap root.b root.c s₁ ∧ edge.head = lineMap root.b root.c s₂

theorem p3_edge_children_on_wheel_segment (radius rotation : ℝ)
    (edge child : P3TypedEdge)
    (h : P3EdgeOnWheelSegment radius rotation edge)
    (hc : child ∈ p3EdgeChildren edge inverseGoldenRatio) :
    P3EdgeOnWheelSegment radius rotation child := by
  rcases h with ⟨root, hr, s₁, s₂, hs₁₀, hs₁₁, hs₂₀, hs₂₁, htail, hhead⟩
  let u : ℝ := (1 - inverseGoldenRatio) * s₁ + inverseGoldenRatio * s₂
  have ht₀ := le_of_lt inverse_golden_ratio_range.1
  have ht₁ := le_of_lt inverse_golden_ratio_range.2
  have hu₀ : 0 ≤ u := by positivity
  have hu₁ : u ≤ 1 := by dsimp [u]; nlinarith
  have hz : lineMap edge.tail edge.head inverseGoldenRatio = lineMap root.b root.c u := by
    rw [htail, hhead, lerp_segment_composition]
  cases edge with
  | mk edgeType tail head =>
    cases edgeType
    · simp only [p3EdgeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨root, hr, u, s₂, hu₀, hu₁, hs₂₀, hs₂₁, hz, hhead⟩
      · exact ⟨root, hr, s₁, u, hs₁₀, hs₁₁, hu₀, hu₁, htail, hz⟩
    · simp only [p3EdgeChildren, List.mem_singleton] at hc
      subst child
      exact ⟨root, hr, s₁, s₂, hs₁₀, hs₁₁, hs₂₀, hs₂₁, htail, hhead⟩
    · simp only [p3EdgeChildren, List.mem_singleton] at hc
      subst child
      exact ⟨root, hr, s₁, s₂, hs₁₀, hs₁₁, hs₂₀, hs₂₁, htail, hhead⟩
    · simp only [p3EdgeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨root, hr, s₂, u, hs₂₀, hs₂₁, hu₀, hu₁, hhead, hz⟩
      · exact ⟨root, hr, u, s₁, hu₀, hu₁, hs₁₀, hs₁₁, hz, htail⟩

theorem p3_boundary_edge_on_wheel_segment (radius rotation : ℝ) (n : ℕ)
    (edge : P3TypedEdge) (h : P3BoundaryEdgeAt radius rotation n edge) :
    P3EdgeOnWheelSegment radius rotation edge := by
  induction h with
  | seed root slot hr hs =>
    subst slot
    refine ⟨root, hr, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · cases root with
      | mk kind a b c => cases kind <;> simp [p3TriangleEdge]
    · cases root with
      | mk kind a b c => cases kind <;> simp [p3TriangleEdge]
  | child n parentEdge childEdge hp hc ih =>
    exact p3_edge_children_on_wheel_segment radius rotation parentEdge childEdge ih hc

theorem p3_wheel_outer_segment_point_bound (radius rotation : ℝ) (root : Triangle)
    (hr : root ∈ p3WheelRoots radius rotation) (s : ℝ) :
    (Real.cos (Real.pi / 10) * radius) ^ 2 ≤
      squaredDistance (lineMap root.b root.c s) wheelOrigin := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  let minus := ((2 * (i : ℝ) - 1) * Real.pi) / 10 + rotation
  let plus := ((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation
  have hplus : plus = minus + Real.pi / 5 := by dsimp [plus, minus]; ring
  have hminus : minus = plus + -(Real.pi / 5) := by dsimp [plus, minus]; ring
  unfold p3WheelTriangle
  dsimp only
  split
  · change (Real.cos (Real.pi / 10) * radius) ^ 2 ≤
      squaredDistance (lineMap (wheelRay radius plus) (wheelRay radius minus) s) wheelOrigin
    rw [hplus]
    exact wheel_ray_segment_squared_distance_bound radius minus (Real.pi / 5) s rfl
  · change (Real.cos (Real.pi / 10) * radius) ^ 2 ≤
      squaredDistance (lineMap (wheelRay radius minus) (wheelRay radius plus) s) wheelOrigin
    rw [hminus]
    exact wheel_ray_segment_squared_distance_bound radius plus (-(Real.pi / 5)) s
      (by simp [Real.cos_neg])

theorem p3_boundary_edge_endpoint_radial_bound (radius rotation : ℝ) (n : ℕ)
    (edge : P3TypedEdge) (h : P3BoundaryEdgeAt radius rotation n edge) :
    (Real.cos (Real.pi / 10) * radius) ^ 2 ≤ squaredDistance edge.tail wheelOrigin ∧
      (Real.cos (Real.pi / 10) * radius) ^ 2 ≤ squaredDistance edge.head wheelOrigin := by
  obtain ⟨root, hr, s₁, s₂, _, _, _, _, ht, hh⟩ :=
    p3_boundary_edge_on_wheel_segment radius rotation n edge h
  rw [ht, hh]
  exact ⟨p3_wheel_outer_segment_point_bound radius rotation root hr s₁,
    p3_wheel_outer_segment_point_bound radius rotation root hr s₂⟩

private theorem p3_wheel_ray_match (radius rotation : ℝ) (i : ℕ) (hi : i < 10) :
    wheelRay radius (((2 * (i : ℝ) + 1) * Real.pi) / 10 + rotation) =
      wheelRay radius (((2 * (((i + 1) % 10 : ℕ) : ℝ) - 1) * Real.pi) / 10 + rotation) := by
  by_cases h9 : i = 9
  · subst h9
    norm_num only [Nat.reduceAdd, Nat.reduceMod, Nat.cast_ofNat]
    have he : (19 : ℝ) * Real.pi / 10 + rotation =
        ((-1 : ℝ) * Real.pi / 10 + rotation) + 2 * Real.pi := by ring
    rw [he]
    simp [wheelRay, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hmod : (i + 1) % 10 = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    congr 1; push_cast; ring

theorem p3_wheel_base_edges_compatible (radius rotation : ℝ) (hr : radius ≠ 0) :
    AllEdgesCompatible P3TypedEdge (fun tri => p3Children tri inverseGoldenRatio)
      (p3WheelRoots radius rotation) p3TriangleEdge
      (fun edge => p3EdgeChildren edge inverseGoldenRatio) P3SeedBoundary 0 := by
  intro tri htri slot
  change tri ∈ p3WheelRoots radius rotation at htri
  obtain ⟨i, hi', rfl⟩ := List.mem_map.mp htri
  have hi : i < 10 := List.mem_range.mp hi'
  have hne_idx (j : ℕ) (hj : j < 10) (hij : j ≠ i) :
      p3WheelTriangle radius rotation j ≠ p3WheelTriangle radius rotation i := by
    intro heq
    obtain ⟨p, hp⟩ := triangle_interior_exists (p3WheelTriangle radius rotation j)
    have hp' : InTriangleInterior p (p3WheelTriangle radius rotation i).a
        (p3WheelTriangle radius rotation i).b (p3WheelTriangle radius rotation i).c := by
      rw [← heq]; exact hp
    exact p3_wheel_pairwise_disjoint radius rotation j i hr hj hi hij p hp hp'
  cases slot
  · by_cases heven : i % 2 = 0
    · let j := (i + 1) % 10
      have hj : j < 10 := Nat.mod_lt _ (by decide)
      have hjodd : j % 2 ≠ 0 := by dsimp [j]; omega
      refine Or.inl ⟨p3WheelTriangle radius rotation j, .ab,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩,
        hne_idx j hj (by dsimp [j]; omega), ?_⟩
      simp only [p3TriangleEdge, p3WheelTriangle, heven, hjodd, ↓reduceIte]
      simpa [j] using congrArg (TypedEdge.mk P3EdgeType.splitEdge wheelOrigin)
        (p3_wheel_ray_match radius rotation i hi)
    · let j := (i + 9) % 10
      have hj : j < 10 := Nat.mod_lt _ (by decide)
      have hjeven : j % 2 = 0 := by dsimp [j]; omega
      have hnext : (j + 1) % 10 = i := by dsimp [j]; omega
      refine Or.inl ⟨p3WheelTriangle radius rotation j, .ab,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩,
        hne_idx j hj (by dsimp [j]; omega), ?_⟩
      simp only [p3TriangleEdge, p3WheelTriangle, heven, hjeven, ↓reduceIte]
      have hm := p3_wheel_ray_match radius rotation j hj
      rw [hnext] at hm
      exact congrArg (TypedEdge.mk P3EdgeType.splitEdge wheelOrigin) hm.symm
  · exact Or.inr (BoundaryEdgeAt.seed _ _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) rfl)
  · by_cases heven : i % 2 = 0
    · let j := (i + 9) % 10
      have hj : j < 10 := Nat.mod_lt _ (by decide)
      have hjodd : j % 2 ≠ 0 := by dsimp [j]; omega
      have hnext : (j + 1) % 10 = i := by dsimp [j]; omega
      refine Or.inl ⟨p3WheelTriangle radius rotation j, .ca,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩,
        hne_idx j hj (by dsimp [j]; omega), ?_⟩
      simp only [p3TriangleEdge, p3WheelTriangle, heven, hjodd, ↓reduceIte]
      have hm := p3_wheel_ray_match radius rotation j hj
      rw [hnext] at hm
      exact congrArg (fun p => TypedEdge.mk P3EdgeType.plainEdge p wheelOrigin) hm.symm
    · let j := (i + 1) % 10
      have hj : j < 10 := Nat.mod_lt _ (by decide)
      have hjeven : j % 2 = 0 := by dsimp [j]; omega
      refine Or.inl ⟨p3WheelTriangle radius rotation j, .ca,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩,
        hne_idx j hj (by dsimp [j]; omega), ?_⟩
      simp only [p3TriangleEdge, p3WheelTriangle, heven, hjeven, ↓reduceIte]
      simpa [j] using congrArg (fun p => TypedEdge.mk P3EdgeType.plainEdge p wheelOrigin)
        (p3_wheel_ray_match radius rotation i hi)

/-- Every edge of every P3 half-triangle at every finite depth {name}`n` is either
shared with a distinct half-triangle or lies on the wheel boundary closure. -/
theorem p3_wheel_levels_all_edges_compatible (radius rotation : ℝ) (hr : radius ≠ 0) :
    ∀ n, AllEdgesCompatible P3TypedEdge (fun tri => p3Children tri inverseGoldenRatio)
      (p3WheelRoots radius rotation) p3TriangleEdge
      (fun edge => p3EdgeChildren edge inverseGoldenRatio) P3SeedBoundary n := by
  apply all_edges_compatible_induction
  · exact p3_wheel_base_edges_compatible radius rotation hr
  · intro n parent hp
    obtain ⟨root, hroot, hd⟩ := (mem_triangleLevels _ _ n parent).mp hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hroot
    exact descendant_nondegenerate (p3_wheel_nondegenerate radius rotation i hr)
      (fun p c hn hc => p3_step_nondegenerate p c inverseGoldenRatio
        inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hn hc) hd
  · exact fun parent child hn hc =>
      p3_child_edge_parent_or_sibling parent child inverseGoldenRatio hn hc
  · exact fun parent slot edge he =>
      p3_parent_edge_child parent inverseGoldenRatio slot edge he
  · intro n left right hl hr' hne leftChild rightChild hlc hrc
    obtain ⟨lroot, hlroot, hleft⟩ := (mem_triangleLevels _ _ n left).mp hl
    obtain ⟨rroot, hrroot, hright⟩ := (mem_triangleLevels _ _ n right).mp hr'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hlroot
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hrroot
    apply p3_children_of_disjoint_parents_ne _ _ _ _ inverseGoldenRatio
      inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hlc hrc
    exact p3_wheel_patch_disjoint radius rotation i j hr
      (List.mem_range.mp hi) (List.mem_range.mp hj) hleft hright hne

/-- At every finite depth {name}`n`, any P3 half-triangle with a seam endpoint in the
closed inner disk ({lit}`|p| ≤ 0.9 · |radius|`) has a unique distinct same-kind
seam partner on the opposite side of the seam. -/
theorem p3_wheel_interior_disk_has_unique_partner (radius rotation : ℝ)
    (hr : radius ≠ 0) (n : ℕ) (tri : Triangle) (p : ℂ)
    (htri : tri ∈ triangleLevels (fun x => p3Children x inverseGoldenRatio)
      (p3WheelRoots radius rotation) n)
    (hp : p = tri.b ∨ p = tri.c)
    (hinside : squaredDistance p wheelOrigin ≤ (9 / 10 * radius) ^ 2) :
    ∃ partner, partner ∈ triangleLevels (fun x => p3Children x inverseGoldenRatio)
      (p3WheelRoots radius rotation) n ∧ partner ≠ tri ∧
      SameOrderedSeam tri partner ∧
      ∀ other ∈ triangleLevels (fun x => p3Children x inverseGoldenRatio)
        (p3WheelRoots radius rotation) n,
          SameSeamSegment tri other → other = tri ∨ other = partner := by
  have hpartner : ∃ partner,
      partner ∈ triangleLevels (fun x => p3Children x inverseGoldenRatio)
        (p3WheelRoots radius rotation) n ∧ partner ≠ tri ∧ SameOrderedSeam tri partner := by
    rcases p3_wheel_levels_all_edges_compatible radius rotation hr n tri htri .bc with
        ⟨partner, slot, hpMem, hne, heq⟩ | hbound
    · obtain ⟨rfl, hs⟩ := p3_seam_edge_read tri partner slot heq
      exact ⟨partner, hpMem, hne, hs⟩
    · exfalso
      obtain ⟨hb, hc⟩ := p3_boundary_edge_endpoint_radial_bound radius rotation n
        (p3TriangleEdge tri .bc) hbound
      have hfactor := wheel_inradius_factor_exceeds_nine_tenths
      have hcos : 0 ≤ Real.cos (Real.pi / 10) :=
        le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
          by linarith [Real.pi_pos]⟩)
      have hstrict : (9 / 10 * radius) ^ 2 < (Real.cos (Real.pi / 10) * radius) ^ 2 := by
        have hsq : (9 / 10 : ℝ) ^ 2 < Real.cos (Real.pi / 10) ^ 2 := by
          have h := mul_pos (sub_pos.mpr hfactor)
            (add_pos_of_nonneg_of_pos hcos (by norm_num : (0 : ℝ) < 9 / 10))
          nlinarith
        nlinarith [mul_lt_mul_of_pos_right hsq (sq_pos_of_ne_zero hr)]
      cases hp with
      | inl hp =>
        subst p
        have hb' : (Real.cos (Real.pi / 10) * radius) ^ 2 ≤ squaredDistance tri.b wheelOrigin := by
          cases hkind : tri.kind <;> simpa [p3TriangleEdge, hkind] using hb
        exact (lt_of_le_of_lt hinside (lt_of_lt_of_le hstrict hb')).false
      | inr hp =>
        subst p
        have hc' : (Real.cos (Real.pi / 10) * radius) ^ 2 ≤ squaredDistance tri.c wheelOrigin := by
          cases hkind : tri.kind <;> simpa [p3TriangleEdge, hkind] using hc
        exact (lt_of_le_of_lt hinside (lt_of_lt_of_le hstrict hc')).false
  obtain ⟨partner, hpMem, hne, hs⟩ := hpartner
  refine ⟨partner, hpMem, hne, hs, ?_⟩
  intro other ho hseg
  exact seam_at_most_two_of_pairwise_disjoint
    (triangleLevels (fun x => p3Children x inverseGoldenRatio) (p3WheelRoots radius rotation) n)
    (fun x hx => by
      obtain ⟨root, hroot, hd⟩ := (mem_triangleLevels _ _ n x).mp hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hroot
      exact descendant_nondegenerate (p3_wheel_nondegenerate radius rotation i hr)
        (fun p c hn hc => p3_step_nondegenerate p c inverseGoldenRatio
          inverse_golden_ratio_range.1 inverse_golden_ratio_range.2 hn hc) hd)
    (fun l r hl hr' hne' => by
      obtain ⟨lroot, hlroot, hleft⟩ := (mem_triangleLevels _ _ n l).mp hl
      obtain ⟨rroot, hrroot, hright⟩ := (mem_triangleLevels _ _ n r).mp hr'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hlroot
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hrroot
      exact p3_wheel_patch_disjoint radius rotation i j hr
        (List.mem_range.mp hi) (List.mem_range.mp hj) hleft hright hne')
    tri partner other htri hpMem ho hne.symm hs.2 hseg

end Tessella.Proofs
