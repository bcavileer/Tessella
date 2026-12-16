module

public import Tessella.Proofs.Tilings.Penrose.Substitution.WheelMultiplicity


/-!
# Tessella.Proofs.Tilings.Penrose.Substitution.EdgeInvariant

* **Assurance tier:** Exact model (Mathlib proof).
* **Proof boundary:** Proves properties of the exact mathematical model under standard axioms; does not verify host {name}`Float` pruning or rendering.
-/

@[expose] public section

namespace Tessella.Proofs

structure TypedEdge (edgeType : Type) where
  type : edgeType
  tail : ℂ
  head : ℂ

inductive EdgeSlot
  | ab
  | bc
  | ca

inductive BoundaryEdgeAt (E : Type) (roots : List Triangle)
    (edgeOf : Triangle → EdgeSlot → E) (edgeChildren : E → List E)
    (seedBoundary : Triangle → EdgeSlot → Prop) : ℕ → E → Prop
  | seed (root : Triangle) (slot : EdgeSlot) :
      root ∈ roots → seedBoundary root slot →
        BoundaryEdgeAt E roots edgeOf edgeChildren seedBoundary 0 (edgeOf root slot)
  | child (n : ℕ) (parentEdge childEdge : E) :
      BoundaryEdgeAt E roots edgeOf edgeChildren seedBoundary n parentEdge →
        childEdge ∈ edgeChildren parentEdge →
          BoundaryEdgeAt E roots edgeOf edgeChildren seedBoundary (n + 1) childEdge

def AllEdgesCompatible (E : Type) (step : Triangle → List Triangle)
    (roots : List Triangle) (edgeOf : Triangle → EdgeSlot → E)
    (edgeChildren : E → List E) (seedBoundary : Triangle → EdgeSlot → Prop)
    (n : ℕ) : Prop :=
  ∀ tri ∈ triangleLevels step roots n, ∀ slot,
    (∃ partner partnerSlot, partner ∈ triangleLevels step roots n ∧ partner ≠ tri ∧
      edgeOf tri slot = edgeOf partner partnerSlot) ∨
      BoundaryEdgeAt E roots edgeOf edgeChildren seedBoundary n (edgeOf tri slot)

theorem all_edges_compatible_induction (E : Type) (step : Triangle → List Triangle)
    (roots : List Triangle) (edgeOf : Triangle → EdgeSlot → E)
    (edgeChildren : E → List E) (seedBoundary : Triangle → EdgeSlot → Prop)
    (hbase : AllEdgesCompatible E step roots edgeOf edgeChildren seedBoundary 0)
    (hnondegenerate : ∀ n parent, parent ∈ triangleLevels step roots n →
      TriangleNondegenerate parent)
    (hlocal : ∀ parent child, TriangleNondegenerate parent → child ∈ step parent →
      ∀ slot,
        (∃ parentSlot, edgeOf child slot ∈ edgeChildren (edgeOf parent parentSlot)) ∨
          ∃ sibling siblingSlot, sibling ∈ step parent ∧ sibling ≠ child ∧
            edgeOf child slot = edgeOf sibling siblingSlot)
    (hparent : ∀ parent parentSlot childEdge,
      childEdge ∈ edgeChildren (edgeOf parent parentSlot) →
        ∃ child childSlot, child ∈ step parent ∧ edgeOf child childSlot = childEdge)
    (hchildren_ne : ∀ n left right, left ∈ triangleLevels step roots n →
      right ∈ triangleLevels step roots n → left ≠ right → ∀ leftChild rightChild,
        leftChild ∈ step left → rightChild ∈ step right → leftChild ≠ rightChild) :
    ∀ n, AllEdgesCompatible E step roots edgeOf edgeChildren seedBoundary n := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    intro child hchild slot
    rw [triangleLevels, List.mem_flatMap] at hchild
    obtain ⟨parent, hparentMem, hc⟩ := hchild
    rcases hlocal parent child (hnondegenerate n parent hparentMem) hc slot with
        hderived | hsibling
    · obtain ⟨parentSlot, hchildEdge⟩ := hderived
      rcases ih parent hparentMem parentSlot with hpartner | hboundary
      · obtain ⟨partnerParent, partnerSlot, hpartnerMem, hne, heq⟩ := hpartner
        have hedge : edgeOf child slot ∈ edgeChildren (edgeOf partnerParent partnerSlot) := by
          rw [← heq]
          exact hchildEdge
        obtain ⟨partner, partnerChildSlot, hp, hpedge⟩ :=
          hparent partnerParent partnerSlot _ hedge
        refine Or.inl ⟨partner, partnerChildSlot, ?_, ?_, ?_⟩
        · rw [triangleLevels, List.mem_flatMap]
          exact ⟨partnerParent, hpartnerMem, hp⟩
        · exact (hchildren_ne n parent partnerParent hparentMem hpartnerMem hne.symm
            child partner hc hp).symm
        · exact hpedge.symm
      · exact Or.inr (BoundaryEdgeAt.child n _ _ hboundary hchildEdge)
    · obtain ⟨sibling, siblingSlot, hs, hne, heq⟩ := hsibling
      refine Or.inl ⟨sibling, siblingSlot, ?_, hne, heq⟩
      rw [triangleLevels, List.mem_flatMap]
      exact ⟨parent, hparentMem, hs⟩

end Tessella.Proofs
