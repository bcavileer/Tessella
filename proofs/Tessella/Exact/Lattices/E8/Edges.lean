module

public import Tessella.Exact.Lattices.E8.Roots

/-! Kernel-checked nearest-neighbour properties of the finite E8 shell. -/

public section

namespace Tessella.Exact.E8

theorem edgesFrom_spec (rs : List (Root × Nat))
    (hs : rs.Pairwise (fun a b => a.2 < b.2)) (i j : Nat) :
    (i, j) ∈ edgesFrom rs ↔ ∃ a b, (a, i) ∈ rs ∧ (b, j) ∈ rs ∧ i < j ∧ dot a b = 4 := by
  induction rs with
  | nil => simp [edgesFrom]
  | cons head tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    rcases head with ⟨root, index⟩
    simp only [edgesFrom, List.mem_append, List.mem_filterMap, beq_iff_eq,
      List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨⟨other, otherIndex⟩, hmem, hcond⟩ | he)
      · split at hcond
        next hd =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hcond
          rcases hcond with ⟨rfl, rfl⟩
          exact ⟨root, other, Or.inl ⟨rfl, rfl⟩, Or.inr hmem, hhead _ hmem, by simpa using hd⟩
        next => contradiction
      · obtain ⟨a, b, ha, hb, hij, hd⟩ := (ih htail).mp he
        exact ⟨a, b, Or.inr ha, Or.inr hb, hij, hd⟩
    · rintro ⟨a, b, ha, hb, hij, hd⟩
      rcases ha with ha | ha
      · rcases ha with ⟨rfl, rfl⟩
        rcases hb with hb | hb
        · rcases hb with ⟨rfl, rfl⟩
          omega
        · left
          exact ⟨(b, j), hb, by simp [hd]⟩
      · rcases hb with hb | hb
        · rcases hb with ⟨rfl, rfl⟩
          have := hhead _ ha
          omega
        · right
          exact (ih htail).mpr ⟨a, b, ha, hb, hij, hd⟩

private theorem zipIdx_ordered (rs : List Root) (k : Nat) :
    (rs.zipIdx k).Pairwise (fun a b => a.2 < b.2) := by
  induction rs generalizing k with
  | nil => simp
  | cons head tail ih =>
      rw [List.zipIdx_cons, List.pairwise_cons]
      refine ⟨?_, ih (k + 1)⟩
      intro pair hp
      obtain ⟨_, h, _⟩ := List.mem_zipIdx hp
      simp only at h ⊢
      omega

theorem edge_mem_iff (i j : Nat) :
    (i, j) ∈ edges ↔
      ∃ (hi : i < roots.length) (hj : j < roots.length),
        i < j ∧ dot roots[i] roots[j] = 4 := by
  rw [edges, edgesFrom_spec _ (zipIdx_ordered roots 0)]
  constructor
  · rintro ⟨a, b, ha, hb, hij, hd⟩
    obtain ⟨_, hi, hrooti⟩ := List.mem_zipIdx ha
    obtain ⟨_, hj, hrootj⟩ := List.mem_zipIdx hb
    simp only [Nat.zero_add, Nat.sub_zero] at hi hj hrooti hrootj
    exact ⟨hi, hj, hij, by simpa [hrooti, hrootj] using hd⟩
  · rintro ⟨hi, hj, hij, hd⟩
    refine ⟨roots[i], roots[j], ?_, ?_, hij, hd⟩
    · have h := List.getElem_mem (l := roots.zipIdx 0) (n := i) (by simpa using hi)
      simpa [List.getElem_zipIdx] using h
    · have h := List.getElem_mem (l := roots.zipIdx 0) (n := j) (by simpa using hj)
      simpa [List.getElem_zipIdx] using h

theorem edgesFrom_nodup (rs : List (Root × Nat))
    (hs : rs.Pairwise (fun a b => a.2 < b.2)) : (edgesFrom rs).Nodup := by
  induction rs with
  | nil => simp [edgesFrom]
  | cons head tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    rcases head with ⟨root, index⟩
    rw [edgesFrom, List.nodup_append]
    refine ⟨?_, ih htail, ?_⟩
    · apply List.pairwise_filterMap.mpr
      apply htail.imp
      intro a b hab x hx y hy
      rcases a with ⟨ar, ai⟩
      rcases b with ⟨br, bi⟩
      simp only at hab hx hy
      split at hx <;> split at hy
      · simp only [Option.some.injEq] at hx hy
        subst x
        subst y
        intro he
        have he' := congrArg Prod.snd he
        simp only at he'
        omega
      · contradiction
      · contradiction
      · contradiction
    · intro a ha b hb
      obtain ⟨⟨other, otherIndex⟩, hother, heq⟩ := List.mem_filterMap.mp ha
      rcases b with ⟨i, j⟩
      obtain ⟨left, right, hl, hr, hij, hd⟩ := (edgesFrom_spec tail htail i j).mp hb
      have h := hhead _ hl
      simp only at h
      dsimp only at heq
      split at heq
      · simp only [Option.some.injEq] at heq
        subst a
        intro he
        have he' := congrArg Prod.fst he
        simp only at he'
        omega
      · contradiction

theorem edges_nodup : edges.Nodup :=
  edgesFrom_nodup _ (zipIdx_ordered roots 0)

theorem nearestCheck_spec (rs : List Root) (h : nearestCheck rs = true)
    {left right : Root} (hl : left ∈ rs) (hr : right ∈ rs) (hne : left ≠ right) :
    8 ≤ doubledDistanceSq left right ∧
      (doubledDistanceSq left right = 8 ↔ dot left right = 4) := by
  induction rs with
  | nil => contradiction
  | cons root rest ih =>
      simp only [nearestCheck, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at h
      rcases List.mem_cons.mp hl with rfl | hl
      · exact h.1 _ ((List.mem_cons.mp hr).resolve_left (Ne.symm hne))
      · rcases List.mem_cons.mp hr with rfl | hr
        · rw [doubledDistanceSq_comm, dot_comm]
          exact h.1 _ ((List.mem_cons.mp hl).resolve_left hne)
        · exact ih h.2 hl hr

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem edges_count : edges.length = 6720 := by decide +kernel

theorem nearest (left right : Root) (hl : left ∈ roots) (hr : right ∈ roots)
    (hne : left ≠ right) :
    8 ≤ doubledDistanceSq left right ∧
      (doubledDistanceSq left right = 8 ↔ dot left right = 4) :=
  nearestCheck_spec roots (by decide +kernel) hl hr hne

theorem edge_mem_iff_nearest (i j : Nat) :
    (i, j) ∈ edges ↔
      ∃ (hi : i < roots.length) (hj : j < roots.length),
        i < j ∧ doubledDistanceSq roots[i] roots[j] = 8 := by
  rw [edge_mem_iff]
  constructor <;> rintro ⟨hi, hj, hij, h⟩ <;> refine ⟨hi, hj, hij, ?_⟩
  · have hn := nearest roots[i] roots[j] (List.getElem_mem hi) (List.getElem_mem hj)
      (by intro he; have := roots_nodup.getElem_inj.mp he; omega)
    exact hn.2.mpr h
  · have hn := nearest roots[i] roots[j] (List.getElem_mem hi) (List.getElem_mem hj)
      (by intro he; have := roots_nodup.getElem_inj.mp he; omega)
    exact hn.2.mp h

end Tessella.Exact.E8
