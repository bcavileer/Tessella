module

/-!
# Foundations series mark: a natural-deduction tree

The tree is the derivation of {lit}`A ∧ B → B ∧ A`. Assume {lit}`A ∧ B`, take it apart with
both and-eliminations, rebuild the parts with and-introduction in the other order, and
discharge the assumption with implication-introduction. A small checker reads the derivation.
It is proved sound for truth-table semantics, so the conclusion it accepts is a tautology. The
drawing is laid out from the same derivation: each formula is a dot, and each rule is a bar
with its premises above and its conclusion below.
-/

@[expose] public section

namespace Tessella.Exact.Marks.ProofTree

inductive Formula where
  | atom (index : Nat)
  | and (left right : Formula)
  | imp (premise conclusion : Formula)
  deriving DecidableEq, Repr

inductive Derivation where
  | hyp (formula : Formula)
  | andIntro (left right : Derivation)
  | andElimLeft (premise : Derivation)
  | andElimRight (premise : Derivation)
  | impIntro (assumption : Formula) (body : Derivation)
  deriving Repr

/-- The formula {lean}`d` proves from the open assumptions {lean}`ctx`, if the rules are
followed. -/
def conclusion (ctx : List Formula) : (d : Derivation) → Option Formula
  | .hyp f => if f ∈ ctx then some f else none
  | .andIntro l r =>
      match conclusion ctx l, conclusion ctx r with
      | some a, some b => some (.and a b)
      | _, _ => none
  | .andElimLeft d =>
      match conclusion ctx d with
      | some (.and a _) => some a
      | _ => none
  | .andElimRight d =>
      match conclusion ctx d with
      | some (.and _ b) => some b
      | _ => none
  | .impIntro a d =>
      match conclusion (a :: ctx) d with
      | some b => some (.imp a b)
      | none => none

def eval (v : Nat → Bool) : Formula → Bool
  | .atom i => v i
  | .and a b => eval v a && eval v b
  | .imp a b => !eval v a || eval v b

/-- Whatever the checker accepts is true under every valuation that makes the open
assumptions true. -/
theorem sound (v : Nat → Bool) :
    ∀ (d : Derivation) (ctx : List Formula) (f : Formula),
      conclusion ctx d = some f → (∀ g ∈ ctx, eval v g = true) → eval v f = true := by
  intro d
  induction d with
  | hyp g =>
      intro ctx f h hctx
      simp only [conclusion] at h
      split at h
      · cases h; exact hctx _ ‹_›
      · cases h
  | andIntro l r ihl ihr =>
      intro ctx f h hctx
      simp only [conclusion] at h
      split at h
      · rename_i a b hl hr
        cases h
        simp [eval, ihl ctx a hl hctx, ihr ctx b hr hctx]
      · cases h
  | andElimLeft d ih =>
      intro ctx f h hctx
      simp only [conclusion] at h
      split at h
      · rename_i a b hd
        cases h
        have := ih ctx _ hd hctx
        simp only [eval, Bool.and_eq_true] at this
        exact this.1
      · cases h
  | andElimRight d ih =>
      intro ctx f h hctx
      simp only [conclusion] at h
      split at h
      · rename_i a b hd
        cases h
        have := ih ctx _ hd hctx
        simp only [eval, Bool.and_eq_true] at this
        exact this.2
      · cases h
  | impIntro a d ih =>
      intro ctx f h hctx
      simp only [conclusion] at h
      split at h
      · rename_i b hd
        cases h
        cases ha : eval v a
        · simp [eval, ha]
        · have := ih (a :: ctx) b hd (by
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact ha
            · exact hctx g hg)
          simp [eval, this]
      · cases h

def A : Formula := .atom 0
def B : Formula := .atom 1

def swap : Derivation :=
  .impIntro (.and A B)
    (.andIntro (.andElimRight (.hyp (.and A B))) (.andElimLeft (.hyp (.and A B))))

theorem swap_proves : conclusion [] swap = some (.imp (.and A B) (.and B A)) := by decide

theorem swap_tautology (v : Nat → Bool) : eval v (.imp (.and A B) (.and B A)) = true :=
  sound v swap [] _ swap_proves (by simp)

/-! ## Layout -/

inductive Role where
  | assumption
  | step
  | conclusion
  deriving DecidableEq, Repr

/-- A formula in the drawing: horizontal position in leaf widths, and height above the
conclusion in rule steps. -/
structure Node where
  x : Rat
  height : Nat
  role : Role
  deriving Repr

/-- A rule bar between a conclusion at {lit}`height` and its premises one step above. -/
structure Bar where
  left : Rat
  right : Rat
  height : Nat
  deriving Repr

def premises : Derivation → List Derivation
  | .hyp _ => []
  | .andIntro l r => [l, r]
  | .andElimLeft d => [d]
  | .andElimRight d => [d]
  | .impIntro _ d => [d]

def leaves : Derivation → Nat
  | .hyp _ => 1
  | .andIntro l r => leaves l + leaves r
  | .andElimLeft d => leaves d
  | .andElimRight d => leaves d
  | .impIntro _ d => leaves d

structure Diagram where
  nodes : List Node
  bars : List Bar
  /-- Segments from a conclusion up to each of its premises: {lit}`((x, height), (x, height))`. -/
  stems : List ((Rat × Nat) × (Rat × Nat))
  deriving Repr

/-- Join the drawings of the premises, which start at the given leaf offsets, under one rule
bar. -/
def rule (left : Rat) (height : Nat) (role : Role) (width : Nat)
    (parts : List (Rat × Nat × Diagram)) : Diagram :=
  let x := left + (width : Rat) / 2
  { nodes := ⟨x, height, role⟩ :: parts.flatMap (·.2.2.nodes)
    bars := ⟨left, left + width, height⟩ :: parts.flatMap (·.2.2.bars)
    stems := parts.map (fun (start, w, _) => ((x, height), (start + (w : Rat) / 2, height + 1))) ++
      parts.flatMap (·.2.2.stems) }

/-- The drawing of a subtree whose leaves start at {lean}`left`. -/
def layout (left : Rat) (height : Nat) (role : Role) : Derivation → Diagram
  | .hyp _ => ⟨[⟨left + 1 / 2, height, .assumption⟩], [], []⟩
  | .andIntro l r =>
      rule left height role (leaves l + leaves r)
        [(left, leaves l, layout left (height + 1) .step l),
          (left + leaves l, leaves r, layout (left + leaves l) (height + 1) .step r)]
  | .andElimLeft d => rule left height role (leaves d) [(left, leaves d, layout left (height + 1) .step d)]
  | .andElimRight d => rule left height role (leaves d) [(left, leaves d, layout left (height + 1) .step d)]
  | .impIntro _ d => rule left height role (leaves d) [(left, leaves d, layout left (height + 1) .step d)]

def diagram : Diagram := layout 0 0 .conclusion swap

/-- Six formulas, four rule bars, and two discharged assumptions at the top. -/
theorem diagram_shape :
    diagram.nodes.length = 6 ∧ diagram.bars.length = 4 ∧
      (diagram.nodes.filter (·.role == .assumption)).length = 2 := by
  decide +kernel

end Tessella.Exact.Marks.ProofTree
