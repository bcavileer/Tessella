module

public import Tessella.Proofs.Dynamics.CellularAutomaton
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Pi
public import Mathlib.Topology.UniformSpace.DiscreteUniformity

/-!
# Cylinder notions and Mathlib's uniform structure

The Kůrka notions in {lit}`CellularAutomaton.lean` are stated with cylinders: two
sequences are close when they agree on a window {lit}`0, …, m - 1`. With a discrete
uniformity on the alphabet, the product uniformity on {lit}`ℕ → A` has exactly these
windows as a basis. So an equicontinuity point in the cylinder sense is a point where
the family of iterates is {lit}`EquicontinuousAt` in Mathlib's sense, and sensitivity
is the absence of such points. This is what lets the definitions be compared with
Mathlib's, or offered next to them.
-/

@[expose] public section

namespace Tessella.Dynamics

open Filter Topology Uniformity

variable {A : Type*} [UniformSpace A] [DiscreteUniformity A]

/-- The window relation: {lit}`u` and {lit}`v` agree on {lit}`0, …, m - 1`. -/
def windowRel (m : ℕ) : Set ((ℕ → A) × (ℕ → A)) := {p | AgreeOn m p.1 p.2}

theorem windowRel_mem_uniformity (m : ℕ) : windowRel (A := A) m ∈ 𝓤 (ℕ → A) := by
  have h : windowRel (A := A) m = ⋂ i ∈ Finset.range m, {p : (ℕ → A) × (ℕ → A) | p.1 i = p.2 i} := by
    ext p; simp [windowRel, AgreeOn]
  rw [h, Finset.iInter_mem_sets]
  intro i _
  rw [Pi.uniformity]
  refine mem_iInf_of_mem i ⟨SetRel.id, ?_, fun p hp => hp⟩
  rw [DiscreteUniformity.eq_principal_setRelId]
  exact mem_principal_self _

theorem exists_windowRel_subset {U : Set ((ℕ → A) × (ℕ → A))} (hU : U ∈ 𝓤 (ℕ → A)) :
    ∃ m, windowRel m ⊆ U := by
  rw [Pi.uniformity, mem_iInf] at hU
  obtain ⟨I, hI, V, hV, rfl⟩ := hU
  obtain ⟨b, hb⟩ := hI.bddAbove
  refine ⟨b + 1, fun p hp => Set.mem_iInter.2 fun i => ?_⟩
  obtain ⟨t, ht, hsub⟩ := hV i
  rw [DiscreteUniformity.eq_principal_setRelId, mem_principal] at ht
  apply hsub
  apply ht
  show p.1 i = p.2 i
  exact hp i (Nat.lt_succ_of_le (hb i.2))

theorem mem_uniformity_iff_windowRel {U : Set ((ℕ → A) × (ℕ → A))} :
    U ∈ 𝓤 (ℕ → A) ↔ ∃ m, windowRel m ⊆ U :=
  ⟨exists_windowRel_subset, fun ⟨m, hm⟩ => mem_of_superset (windowRel_mem_uniformity m) hm⟩

theorem mem_nhds_iff_agreeOn {x : ℕ → A} {s : Set (ℕ → A)} :
    s ∈ 𝓝 x ↔ ∃ n, ∀ y, AgreeOn n x y → y ∈ s := by
  rw [mem_nhds_uniformity_iff_right, mem_uniformity_iff_windowRel]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun y hy => hn (show (x, y) ∈ windowRel n from hy) rfl⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, fun p hp hx => ?_⟩
    obtain ⟨u, v⟩ := p
    simp only at hx
    subst hx
    exact hn v hp

/-- A point is an equicontinuity point in the cylinder sense exactly when the family of
iterates is equicontinuous there for the product uniformity. -/
theorem isEquicontinuityPoint_iff_equicontinuousAt (f : (ℕ → A) → (ℕ → A)) (x : ℕ → A) :
    IsEquicontinuityPoint f x ↔ EquicontinuousAt (fun t : ℕ => f^[t]) x := by
  constructor
  · intro h U hU
    obtain ⟨m, hm⟩ := exists_windowRel_subset hU
    obtain ⟨n, hn⟩ := h m
    exact mem_nhds_iff_agreeOn.2 ⟨n, fun y hy t => hm (hn y hy t)⟩
  · intro h m
    obtain ⟨n, hn⟩ := mem_nhds_iff_agreeOn.1 (h _ (windowRel_mem_uniformity m))
    exact ⟨n, fun y hy t => hn y hy t⟩

/-- Sensitivity in the cylinder sense means no point is a Mathlib equicontinuity point
of the iterates. -/
theorem Sensitive.not_equicontinuousAt {f : (ℕ → A) → (ℕ → A)} (hf : Sensitive f) (x : ℕ → A) :
    ¬ EquicontinuousAt (fun t : ℕ => f^[t]) x := by
  rw [← isEquicontinuityPoint_iff_equicontinuousAt]
  exact hf.not_isEquicontinuityPoint x

end Tessella.Dynamics
