module

public import Tessella.Exact.Algebra.Icosian

/-!
# The 600-cell as an exact simplicial complex

The 120 vertices are the unit icosians, stored as doubled quaternion
coordinates in {lit}`ℤ[φ]`. Two unit vertices are adjacent when their dot
product is {lit}`φ/2`, so doubled coordinates are adjacent when their dot
product is {lit}`2φ`. Faces and cells are the 3- and 4-cliques of that graph.
Every list stores strictly increasing vertex indices.
-/

public section

namespace Tessella.Exact.Cell600

open Icosian

abbrev Face := Nat × Nat × Nat
abbrev Cell := Nat × Nat × Nat × Nat

/-- Doubled coordinates of the 120 vertices, in {lit}`Icosian.units` order. -/
@[expose] def vertices : List Phi4 := unitNumerators

@[expose] def vertex (i : Nat) : Phi4 := vertices.getD i Phi4.zero

/-- The doubled dot product {lit}`2φ` of nearest neighbours. -/
@[expose] def edgeDot : ZPhi := ⟨0, 2⟩

@[expose] def adjacent (i j : Nat) : Bool :=
  Phi4.dot (vertex i) (vertex j) == edgeDot

@[expose] def indices : List Nat := List.range 120

/-- The vertices adjacent to {lit}`i`; generation scans only these. -/
@[expose] def neighbours (i : Nat) : List Nat := indices.filter (adjacent i)

@[expose] def edges : List (Nat × Nat) :=
  indices.flatMap fun i => ((neighbours i).filter (i < ·)).map fun j => (i, j)

@[expose] def faces : List Face :=
  edges.flatMap fun (i, j) =>
    ((neighbours i).filter fun k => j < k && adjacent j k).map fun k => (i, j, k)

@[expose] def cells : List Cell :=
  faces.flatMap fun (i, j, k) =>
    ((neighbours i).filter fun l => k < l && adjacent j l && adjacent k l).map
      fun l => (i, j, k, l)

@[expose] def touchesVertex (i : Nat) (e : Nat × Nat) : Bool := e.1 == i || e.2 == i

@[expose] def hasVertex (i : Nat) (c : Cell) : Bool :=
  i == c.1 || i == c.2.1 || i == c.2.2.1 || i == c.2.2.2

@[expose] def cellHasEdge (e : Nat × Nat) (c : Cell) : Bool :=
  hasVertex e.1 c && hasVertex e.2 c

@[expose] def cellHasFace (f : Face) (c : Cell) : Bool :=
  hasVertex f.1 c && hasVertex f.2.1 c && hasVertex f.2.2 c

/-- The cells around one vertex. -/
@[expose] def star (i : Nat) : List Cell := cells.filter (hasVertex i)

/-- Incidence counts at one vertex, computed inside its star. -/
@[expose] def starCheck (i : Nat) (s : List Cell) : Bool :=
  s.length == 20 &&
    (edges.filter (·.1 == i)).all (fun e => (s.filter (hasVertex e.2)).length == 5) &&
    (faces.filter (·.1 == i)).all fun f =>
      (s.filter fun c => hasVertex f.2.1 c && hasVertex f.2.2 c).length == 2

theorem mem_neighbours (i j : Nat) : j ∈ neighbours i ↔ j < 120 ∧ adjacent i j = true := by
  simp [neighbours, indices]

theorem neighbours_nodup (i : Nat) : (neighbours i).Nodup := List.nodup_range.filter _

theorem edge_mem_iff (i j : Nat) :
    (i, j) ∈ edges ↔ i < j ∧ j < 120 ∧ adjacent i j = true := by
  simp only [edges, indices, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    mem_neighbours, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, _, b, ⟨⟨hb, hadj⟩, hab⟩, rfl, rfl⟩
    exact ⟨hab, hb, hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨i, by omega, j, ⟨⟨hj, hadj⟩, hij⟩, rfl, rfl⟩

theorem face_mem_iff (i j k : Nat) :
    (i, j, k) ∈ faces ↔
      i < j ∧ j < k ∧ k < 120 ∧ adjacent i j = true ∧ adjacent i k = true ∧
        adjacent j k = true := by
  simp only [faces, List.mem_flatMap, List.mem_map, List.mem_filter, mem_neighbours,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, c, ⟨⟨hc, hac⟩, hbc, hbc'⟩, rfl, rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (edge_mem_iff a b).mp hab
    exact ⟨h1, hbc, hc, h3, hac, hbc'⟩
  · rintro ⟨hij, hjk, hk, hij', hik, hjk'⟩
    exact ⟨i, j, (edge_mem_iff i j).mpr ⟨hij, by omega, hij'⟩, k, ⟨⟨hk, hik⟩, hjk, hjk'⟩,
      rfl, rfl, rfl⟩

theorem cell_mem_iff (i j k l : Nat) :
    (i, j, k, l) ∈ cells ↔
      i < j ∧ j < k ∧ k < l ∧ l < 120 ∧ adjacent i j = true ∧ adjacent i k = true ∧
        adjacent i l = true ∧ adjacent j k = true ∧ adjacent j l = true ∧
          adjacent k l = true := by
  simp only [cells, List.mem_flatMap, List.mem_map, List.mem_filter, mem_neighbours,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, c, habc, d, ⟨⟨hd, had⟩, ⟨hcd, hbd⟩, hcd'⟩, rfl, rfl, rfl, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (face_mem_iff a b c).mp habc
    exact ⟨h1, h2, hcd, hd, h4, h5, had, h6, hbd, hcd'⟩
  · rintro ⟨hij, hjk, hkl, hl, a1, a2, a3, a4, a5, a6⟩
    exact ⟨i, j, k, (face_mem_iff i j k).mpr ⟨hij, hjk, by omega, a1, a2, a4⟩, l,
      ⟨⟨hl, a3⟩, ⟨hkl, a5⟩, a6⟩, rfl, rfl, rfl, rfl⟩

theorem vertices_eq_units : vertices = units.map numerator := unit_decoding.symm

theorem vertices_count : vertices.length = 120 := by
  rw [vertices_eq_units]
  simp [units_count]

theorem vertices_nodup : vertices.Nodup :=
  List.Pairwise.of_map decodeCandidate (fun _ _ h e => h (congrArg decodeCandidate e)) units_nodup

theorem edges_nodup : edges.Nodup := by
  unfold edges
  refine List.pairwise_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · exact List.pairwise_map.mpr (((neighbours_nodup i).filter _).imp fun h e => h (Prod.mk.inj e).2)
  · refine (List.pairwise_lt_range).imp fun {a b} hab x hx y hy he => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact Nat.ne_of_lt hab (Prod.mk.inj he).1

theorem faces_nodup : faces.Nodup := by
  unfold faces
  refine List.pairwise_flatMap.mpr ⟨fun e _ => ?_, edges_nodup.imp fun {a b} hab x hx y hy he => ?_⟩
  · exact List.pairwise_map.mpr (((neighbours_nodup _).filter _).imp fun h e =>
      h (Prod.mk.inj (Prod.mk.inj e).2).2)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact hab (Prod.ext (Prod.mk.inj he).1 (Prod.mk.inj (Prod.mk.inj he).2).1)

theorem cells_nodup : cells.Nodup := by
  unfold cells
  refine List.pairwise_flatMap.mpr ⟨fun f _ => ?_, faces_nodup.imp fun {a b} hab x hx y hy he => ?_⟩
  · exact List.pairwise_map.mpr (((neighbours_nodup _).filter _).imp fun h e =>
      h (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    have h1 := (Prod.mk.inj he).1
    have h2 := (Prod.mk.inj (Prod.mk.inj he).2).1
    have h3 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj he).2).2).1
    exact hab (Prod.ext h1 (Prod.ext h2 h3))

-- Each certificate regenerates the complex; checking them one at a time bounds memory.
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem vertex_norm : ∀ v ∈ vertices, Phi4.dot v v = ⟨4, 0⟩ := by decide +kernel

/-- Adjacent vertices are nearest: no other pair has a larger doubled dot product. -/
theorem nearest : ∀ i < 120, ∀ j < 120, i ≠ j →
    ZPhi.isPositive (Phi4.dot (vertex i) (vertex j) - edgeDot) = false := by
  decide +kernel

theorem edges_count : edges.length = 720 := by decide +kernel

theorem faces_count : faces.length = 1200 := by decide +kernel

theorem cells_count : cells.length = 600 := by decide +kernel

theorem vertex_degree : ∀ i < 120, (edges.filter (touchesVertex i)).length = 12 := by
  decide +kernel

private theorem forall_lt_120 {p : Nat → Prop} (h₀ : ∀ i < 30, p i)
    (h₁ : ∀ i < 30, p (30 + i)) (h₂ : ∀ i < 30, p (60 + i)) (h₃ : ∀ i < 30, p (90 + i)) :
    ∀ i < 120, p i := by
  intro i hi
  if a : i < 30 then exact h₀ i a
  else if b : i < 60 then exact (show 30 + (i - 30) = i by omega) ▸ h₁ (i - 30) (by omega)
  else if c : i < 90 then exact (show 60 + (i - 60) = i by omega) ▸ h₂ (i - 60) (by omega)
  else exact (show 90 + (i - 90) = i by omega) ▸ h₃ (i - 90) (by omega)

-- The star check runs in 30-vertex chunks; one declaration over all 120 peaks at 6.4 GiB.
private theorem star₀ : ∀ i < 30, starCheck i (star i) = true := by decide +kernel
private theorem star₁ : ∀ i < 30, starCheck (30 + i) (star (30 + i)) = true := by decide +kernel
private theorem star₂ : ∀ i < 30, starCheck (60 + i) (star (60 + i)) = true := by decide +kernel
private theorem star₃ : ∀ i < 30, starCheck (90 + i) (star (90 + i)) = true := by decide +kernel

private theorem star_certificate : ∀ i < 120, starCheck i (star i) = true :=
  forall_lt_120 star₀ star₁ star₂ star₃

/-- Every vertex lies in 20 cells. -/
theorem vertex_cells : ∀ i < 120, (cells.filter (hasVertex i)).length = 20 := by
  intro i hi
  have h := star_certificate i hi
  simp only [starCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

/-- Every edge lies in 5 cells. -/
theorem edge_cells : ∀ e ∈ edges, (cells.filter (cellHasEdge e)).length = 5 := by
  rintro ⟨i, j⟩ he
  have hi : i < 120 := by have := (edge_mem_iff i j).mp he; omega
  have h := star_certificate i hi
  simp only [starCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have := h.1.2 (i, j) (List.mem_filter.mpr ⟨he, by simp⟩)
  exact (by simpa [star, List.filter_filter, Bool.and_comm] using this :
    (cells.filter fun c => hasVertex i c && hasVertex j c).length = 5)

/-- Every triangular face lies in exactly 2 cells. -/
theorem face_cells : ∀ f ∈ faces, (cells.filter (cellHasFace f)).length = 2 := by
  rintro ⟨i, j, k⟩ hf
  have hi : i < 120 := by have := (face_mem_iff i j k).mp hf; omega
  have h := star_certificate i hi
  simp only [starCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have := h.2 (i, j, k) (List.mem_filter.mpr ⟨hf, by simp⟩)
  exact (by
    simpa [star, List.filter_filter, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
      using this :
    (cells.filter fun c => hasVertex i c && hasVertex j c && hasVertex k c).length = 2)

theorem euler_characteristic :
    (120 : Int) - edges.length + faces.length - cells.length = 0 := by
  rw [edges_count, faces_count, cells_count]; rfl

end Tessella.Exact.Cell600
