module

public import Tessella.Proofs.Runtime.Penrose.P1Bounds

/-!
# P1 generation provenance

Every tile returned by the executable, Float-pruned generator follows an exact
substitution path. This does not prove that pruning preserves coverage.
-/

public section

namespace Tessella.Exact.P1

private def stepState {α : Type} : ForInStep α → α
  | .done a => a
  | .yield a => a

private theorem list_loop_invariant {α β : Type} (xs : List α) (f : α → β → Id (ForInStep β))
    (p : β → Prop) (b : β) (hb : p b)
    (hf : ∀ a ∈ xs, ∀ s, p s → p (stepState (f a s))) :
    p (forIn xs b f) := by
  induction xs generalizing b with
  | nil =>
    rw [List.forIn_nil]
    exact hb
  | cons a xs ih =>
    have hstep := hf a (by simp) b hb
    rw [List.forIn_cons]
    cases h : f a b with
    | done s =>
      change p s
      simpa only [h, stepState] using hstep
    | yield s =>
      change p (forIn xs s f)
      apply ih s
      · simpa only [h, stepState] using hstep
      · intro a ha s hs
        exact hf a (by simp [ha]) s hs

private theorem array_loop_invariant {α β : Type} (xs : Array α) (f : α → β → Id (ForInStep β))
    (p : β → Prop) (b : β) (hb : p b)
    (hf : ∀ a ∈ xs, ∀ s, p s → p (stepState (f a s))) :
    p (forIn xs b f) := by
  rw [← Array.forIn_toList]
  apply list_loop_invariant xs.toList f p b hb
  intro a ha s hs
  exact hf a (Array.mem_toList_iff.mp ha) s hs

private theorem deduplicate_preserves (P : PatchTile → Prop)
    (hretag : ∀ t c, P t → P {t with candidate := c})
    (tiles result : Array PatchTile) (hin : ∀ t ∈ tiles, P t)
    (h : deduplicateTiles tiles = some result) : ∀ t ∈ result, P t := by
  let initial : DedupState := (none, {}, #[])
  let loop := forIn tiles initial dedupStep
  have inv : (loop.1 = none ∨ loop.1 = some none) ∧ ∀ t ∈ loop.2.2, P t := by
    apply array_loop_invariant tiles dedupStep
      (fun s => (s.1 = none ∨ s.1 = some none) ∧ ∀ t ∈ s.2.2, P t) initial
    · simp [initial]
    · intro tile htile s hs
      dsimp only [dedupStep]
      split
      · rename_i index hi
        split
        · rename_i previous hp
          dsimp only [stepState]
          constructor
          · exact Or.inl rfl
          have hprev : P previous := by
            obtain ⟨hl, he⟩ := Array.getElem?_eq_some_iff.mp hp
            apply hs.2 previous
            rw [← he]
            exact Array.getElem_mem hl
          intro t ht
          rw [Array.set!_eq_setIfInBounds] at ht
          rcases Array.mem_or_eq_of_mem_setIfInBounds ht with ht | rfl
          · exact hs.2 t ht
          · exact hretag previous _ hprev
        · dsimp only [stepState]
          exact ⟨Or.inr rfl, hs.2⟩
      · dsimp only [stepState]
        constructor
        · exact Or.inl rfl
        intro t ht
        rcases Array.mem_push.mp ht with ht | rfl
        · exact hs.2 t ht
        · exact hin _ htile
  unfold deduplicateTiles at h
  dsimp only [Id.run, bind, Bind.bind, pure, Pure.pure, Id.instMonad] at h
  change (match loop.1 with | some r => r | none => some loop.2.2) = some result at h
  rcases inv.1 with he | he
  · simp only [he, Option.some.injEq] at h
    simpa [h] using inv.2
  · simp [he] at h

private theorem filter_preserves (P : PatchTile → Prop) (tiles result : Array PatchTile)
    (buckets : Std.HashMap (Int × Int) (Array (Array Zeta10))) (scale : Zeta10)
    (hin : ∀ t ∈ tiles, P t) (h : filterCandidates tiles buckets scale = some result) :
    ∀ t ∈ result, P t := by
  let initial : FilterState := (none, #[])
  let loop := forIn tiles initial (filterStep buckets scale)
  have inv : (loop.1 = none ∨ loop.1 = some none) ∧ ∀ t ∈ loop.2, P t := by
    apply array_loop_invariant tiles (filterStep buckets scale)
      (fun s => (s.1 = none ∨ s.1 = some none) ∧ ∀ t ∈ s.2, P t) initial
    · simp [initial]
    · intro tile htile s hs
      dsimp only [filterStep]
      split
      · split
        · dsimp [stepState]
          exact ⟨Or.inr rfl, hs.2⟩
        · split <;> dsimp only [stepState]
          · constructor
            · exact Or.inl rfl
            · intro t ht
              rcases Array.mem_push.mp ht with ht | rfl
              · exact hs.2 t ht
              · exact hin _ htile
          · exact ⟨Or.inl rfl, hs.2⟩
      · dsimp only [stepState]
        constructor
        · exact Or.inl rfl
        · intro t ht
          rcases Array.mem_push.mp ht with ht | rfl
          · exact hs.2 t ht
          · exact hin _ htile
  unfold filterCandidates at h
  change (match loop.1 with | some r => r | none => some loop.2) = some result at h
  rcases inv.1 with he | he
  · simp only [he, Option.some.injEq] at h
    simpa [h] using inv.2
  · simp [he] at h

private theorem dedup_filter_preserves (P : PatchTile → Prop)
    (hretag : ∀ t c, P t → P {t with candidate := c})
    (tiles result : Array PatchTile) (scale inverseScale : Zeta10)
    (hin : ∀ t ∈ tiles, P t) (h : dedupAndFilter tiles scale inverseScale = some result) :
    ∀ t ∈ result, P t := by
  cases hs : safePoint scale with
  | false => simp [dedupAndFilter, hs] at h
  | true =>
    cases hd : deduplicateTiles tiles with
    | none => simp [dedupAndFilter, hs, hd] at h
    | some unique =>
      cases hb : buildBuckets unique scale inverseScale with
      | none => simp [dedupAndFilter, hs, hd, hb] at h
      | some buckets =>
        have hf : filterCandidates unique buckets inverseScale = some result := by
          simpa [dedupAndFilter, hs, hd, hb] using h
        exact filter_preserves P unique result buckets inverseScale
          (deduplicate_preserves P hretag tiles unique hin hd) hf

private def Good (P : PatchTile → Prop) (s : FilterState) : Prop :=
  (s.1 = none ∨ s.1 = some none) ∧ ∀ t ∈ s.2, P t

private theorem expand_child_good (P : PatchTile → Prop) (box : Tessella.Native.P1.Box) (reach : Float)
    (maxChildren : Nat) (next : PatchTile) (s : FilterState)
    (hs : Good P s) (hn : P next) :
    Good P (stepState (Tessella.Native.P1.expandChild box reach maxChildren next s)) := by
  have hp : ∀ t ∈ s.2.push next, P t := by
    intro t ht
    rcases Array.mem_push.mp ht with ht | rfl
    · exact hs.2 t ht
    · exact hn
  dsimp only [Tessella.Native.P1.expandChild]
  split
  · exact ⟨Or.inr rfl, hs.2⟩
  · split
    · split
      · exact ⟨Or.inr rfl, hs.2⟩
      · exact ⟨Or.inl rfl, hp⟩
    · exact ⟨Or.inl rfl, hs.2⟩

private theorem expand_parent_good (P : PatchTile → Prop) (scale : Zeta10)
    (box : Tessella.Native.P1.Box) (reach : Float) (maxChildren : Nat) (tile : PatchTile) (s : FilterState)
    (hs : Good P s) (ht : ∀ child ∈ children tile scale, P child) :
    Good P (stepState (Tessella.Native.P1.expandParent scale box reach maxChildren tile s)) := by
  let initial : FilterState := (none, s.2)
  let inner := forIn (children tile scale) initial (Tessella.Native.P1.expandChild box reach maxChildren)
  have hi : Good P inner := by
    apply array_loop_invariant (children tile scale) (Tessella.Native.P1.expandChild box reach maxChildren) (Good P) initial
    · exact ⟨Or.inl rfl, hs.2⟩
    · intro next hn state hstate
      exact expand_child_good P box reach maxChildren next state hstate (ht next hn)
  unfold Tessella.Native.P1.expandParent
  change Good P (stepState (match inner.1 with
    | some result => .done (some result, inner.2)
    | none => .yield (none, inner.2)))
  rcases hi.1 with he | he <;> simp only [he, stepState]
  · exact ⟨Or.inl rfl, hi.2⟩
  · exact ⟨Or.inr rfl, hi.2⟩

private theorem expand_preserves (P : PatchTile → Prop) (tiles result : Array PatchTile)
    (scale : Zeta10) (box : Tessella.Native.P1.Box) (reach : Float) (maxChildren : Nat)
    (hchild : ∀ tile ∈ tiles, ∀ child ∈ children tile scale, P child)
    (h : Tessella.Native.P1.expandTiles tiles scale box reach maxChildren = some result) :
    ∀ t ∈ result, P t := by
  let initial : FilterState := (none, #[])
  let loop := forIn tiles initial (Tessella.Native.P1.expandParent scale box reach maxChildren)
  have hi : Good P loop := by
    apply array_loop_invariant tiles (Tessella.Native.P1.expandParent scale box reach maxChildren) (Good P) initial
    · simp [Good, initial]
    · intro tile htile s hs
      exact expand_parent_good P scale box reach maxChildren tile s hs (hchild tile htile)
  unfold Tessella.Native.P1.expandTiles at h
  change (match loop.1 with | some r => r | none => some loop.2) = some result at h
  rcases hi.1 with he | he
  · simp only [he, Option.some.injEq] at h
    simpa [h] using hi.2
  · simp [he] at h

private theorem generate_step_path (depth : Nat) (hd : depth ≤ 24) (box : Tessella.Native.P1.Box)
    (maxTiles maxChildren step n : Nat) (s : FilterState) (result : Array PatchTile)
    (hin : ∀ t ∈ s.2, SubstitutionPath n t)
    (h : Tessella.Native.P1.generateStep depth box maxTiles maxChildren step s = .yield (none, result)) :
    ∀ t ∈ result, SubstitutionPath (n + 1) t := by
  unfold Tessella.Native.P1.generateStep at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · contradiction
          · rename_i hsafe hreach _ expanded hexpand _ deduped hdedup hsize
            cases h
            apply dedup_filter_preserves (SubstitutionPath (n + 1))
              (fun t c ht => SubstitutionPath.retag ht c) expanded result _ _
            · apply expand_preserves (SubstitutionPath (n + 1)) s.2 expanded _ _ _ _
              · intro parent hparent child hchild
                exact SubstitutionPath.child (hin parent hparent) (depth - step - 1) (by omega)
                  (Array.mem_toList_iff.mpr hchild)
              · exact hexpand
            · exact hdedup

private theorem generate_step_form (depth : Nat) (box : Tessella.Native.P1.Box) (maxTiles maxChildren step : Nat)
    (s : FilterState) :
    Tessella.Native.P1.generateStep depth box maxTiles maxChildren step s = .done (some none, s.2) ∨
      ∃ result, Tessella.Native.P1.generateStep depth box maxTiles maxChildren step s = .yield (none, result) := by
  unfold Tessella.Native.P1.generateStep
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · exact Or.inr ⟨_, rfl⟩

private theorem generate_list_paths (depth : Nat) (hd : depth ≤ 24) (box : Tessella.Native.P1.Box)
    (maxTiles maxChildren : Nat) (steps : List Nat) (n : Nat) (s : FilterState)
    (hstate : s.1 = none) (hin : ∀ t ∈ s.2, SubstitutionPath n t) :
    let final := forIn steps s (Tessella.Native.P1.generateStep depth box maxTiles maxChildren)
    final.1 = some none ∨
      ∃ m, m ≤ n + steps.length ∧ final.1 = none ∧
        ∀ t ∈ final.2, SubstitutionPath m t := by
  induction steps generalizing n s with
  | nil =>
    right
    refine ⟨n, by simp, ?_, ?_⟩
    · rw [List.forIn_nil]
      exact hstate
    · rw [List.forIn_nil]
      exact hin
  | cons step steps ih =>
    rcases generate_step_form depth box maxTiles maxChildren step s with he | ⟨out, he⟩
    · left
      rw [List.forIn_cons, he]
      rfl
    · have hp := generate_step_path depth hd box maxTiles maxChildren step n s out hin he
      rw [List.forIn_cons, he]
      change (forIn steps (none, out) (Tessella.Native.P1.generateStep depth box maxTiles maxChildren)).1 =
        some none ∨ _
      rcases ih (n + 1) (none, out) rfl hp with herr | ⟨m, hm, hnone, hpath⟩
      · exact Or.inl herr
      · right
        refine ⟨m, ?_, hnone, hpath⟩
        simp only [List.length_cons]
        omega

/-- Every tile returned by the executable generator has a path of at most 24 steps. -/
theorem generate_paths (depth : Nat) (box : Tessella.Native.P1.Box) (maxTiles maxChildren : Nat)
    (result : Array PatchTile) (h : Tessella.Native.P1.generate depth box maxTiles maxChildren = some result) :
    ∃ n, n ≤ 24 ∧ ∀ t ∈ result, SubstitutionPath n t := by
  unfold Tessella.Native.P1.generate at h
  split at h
  · contradiction
  · rename_i hvalid
    have hf := Bool.eq_false_iff.mpr hvalid
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf
    have hd : depth ≤ 24 := by omega
    let initial : FilterState := (none, #[⟨Kind.star, Zeta10.zero, 0, false⟩])
    let steps := List.range' 0 depth 1
    let final := forIn steps initial (Tessella.Native.P1.generateStep depth box maxTiles maxChildren)
    have hseed : ∀ t ∈ initial.2, SubstitutionPath 0 t := by
      intro t ht
      simp only [initial, Array.mem_singleton] at ht
      subst t
      exact SubstitutionPath.seed
    have hpaths := generate_list_paths depth hd box maxTiles maxChildren steps 0 initial rfl hseed
    change final.1 = some none ∨ ∃ m, m ≤ 0 + steps.length ∧ final.1 = none ∧
      ∀ t ∈ final.2, SubstitutionPath m t at hpaths
    dsimp only at h
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
      Nat.div_one] at h
    change (match final.1 with | some r => r | none => some final.2) = some result at h
    rcases hpaths with he | ⟨m, hm, he, ht⟩
    · simp [he] at h
    · simp only [he, Option.some.injEq] at h
      refine ⟨m, ?_, ?_⟩
      · simp only [steps, List.length_range', Nat.zero_add] at hm
        omega
      · simpa [h] using ht

/-- Every generated center and exact output vertex fits signed 64 bits. -/
theorem generate_int64_safe (depth : Nat) (box : Tessella.Native.P1.Box) (maxTiles maxChildren : Nat)
    (result : Array PatchTile) (h : Tessella.Native.P1.generate depth box maxTiles maxChildren = some result) :
    ∀ tile ∈ result,
      P2.CoordinateBound (2 ^ 63 - 1) tile.center ∧
      ∀ point ∈ (outline tile Zeta10.one).toList,
        P2.CoordinateBound (2 ^ 63 - 1) point := by
  obtain ⟨n, hn, hpaths⟩ := generate_paths depth box maxTiles maxChildren result h
  intro tile ht
  exact ⟨substitution_path_int64 (hpaths tile ht) hn,
    substitution_path_vertices_int64 (hpaths tile ht) hn⟩

end Tessella.Exact.P1
