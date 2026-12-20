module

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

/-!
# One-sided cellular automata

A one-sided cellular automaton on configurations {lit}`ℕ → A` updates every cell
from the cell itself and the next {lit}`r` cells to its right. This file gives:

* the automaton, its global map, and the facts that the global map commutes with
  Mathlib's shift ({lit}`SymbolicDynamics.FullShift.shift`) and is continuous;
* the Curtis–Hedlund–Lyndon theorem on {lit}`ℕ`: for a finite input alphabet, a
  map between configuration spaces is a one-sided sliding block code exactly
  when it is continuous and commutes with the shift. The proof follows the
  compactness argument of the two-sided version in Meta's atlas-lean
  ({lit}`MathlibExt/Dynamics/CurtisHedlundLyndon.lean`, Apache-2.0), adapted to
  one-sided windows;
* Kůrka's notions for one-sided automata, stated with cylinders on the first
  coordinates: equicontinuity points, sensitivity, positive expansiveness, and
  blocking words (also relative to an invariant set).

These are stated for arbitrary maps {lit}`(ℕ → A) → (ℕ → A)`, so they apply to
any automaton's global map.
-/

@[expose] public section

namespace Tessella.Dynamics

open SymbolicDynamics.FullShift

variable {A B : Type*}

/-! ## Automata and their global maps -/

/-- A one-sided cellular automaton with anticipation {lit}`r`: the new value of
cell {lit}`j` is {lit}`rule` applied to cells {lit}`j, …, j + r`. -/
structure OneSidedCA (A : Type*) where
  r : ℕ
  rule : (Fin (r + 1) → A) → A

namespace OneSidedCA

/-- The global map of the automaton. -/
def global (F : OneSidedCA A) (x : ℕ → A) : ℕ → A :=
  fun j => F.rule fun k => x (j + k)

theorem global_apply (F : OneSidedCA A) (x : ℕ → A) (j : ℕ) :
    F.global x j = F.rule fun k => x (j + k) := rfl

/-- The global map commutes with every shift. -/
theorem global_shift (F : OneSidedCA A) (g : ℕ) (x : ℕ → A) :
    F.global (shift g x) = shift g (F.global x) := by
  funext j
  simp [global, Nat.add_assoc]

/-- The global map is continuous in the product topology. -/
theorem continuous_global [TopologicalSpace A] [DiscreteTopology A] (F : OneSidedCA A) :
    Continuous F.global := by
  refine continuous_pi fun j => ?_
  exact continuous_of_discreteTopology.comp
    (continuous_pi fun k => continuous_apply (j + (k : ℕ)))

end OneSidedCA

/-! ## Curtis–Hedlund–Lyndon on ℕ -/

/-- A continuous map into a discrete space is constant near each point on a cylinder. -/
private theorem exists_finset_of_continuous [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B] (G : (ℕ → A) → B) (hG : Continuous G) (x : ℕ → A) :
    ∃ I : Finset ℕ, ∀ y : ℕ → A, (∀ i ∈ I, y i = x i) → G y = G x := by
  have hmem : G ⁻¹' {G x} ∈ nhds x :=
    hG.continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl)
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, hI, t, ht, hsub⟩ := hmem
  refine ⟨hI.toFinset, fun y hy => hsub fun i hi => ?_⟩
  rw [hy i (hI.mem_toFinset.mpr hi)]
  exact mem_of_mem_nhds (ht i)

/-- On a compact configuration space, a continuous map into a discrete space
depends on only finitely many coordinates. -/
private theorem exists_finset_uniform [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] (G : (ℕ → A) → B) (hG : Continuous G) :
    ∃ S : Finset ℕ, ∀ x y : ℕ → A, (∀ i ∈ S, x i = y i) → G x = G y := by
  choose I hI using exists_finset_of_continuous G hG
  let U : (ℕ → A) → Set (ℕ → A) := fun x => {y | ∀ i ∈ I x, y i = x i}
  have hopen : ∀ x, IsOpen (U x) := fun x => by
    have : U x = (↑(I x) : Set ℕ).pi fun i => ({x i} : Set A) := by
      ext y; simp [U, Set.mem_pi]
    rw [this]
    exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ => isOpen_discrete _
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen
    fun y _ => Set.mem_iUnion.2 ⟨y, fun _ _ => rfl⟩
  refine ⟨t.biUnion I, fun x y hxy => ?_⟩
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ t, x ∈ U z := by
    simpa only [Set.mem_iUnion, exists_prop] using ht (Set.mem_univ x)
  have hyz : y ∈ U z := fun i hi => by
    rw [← hxy i (Finset.mem_biUnion.2 ⟨z, hz, hi⟩)]
    exact hxz i hi
  rw [hI z x hxz, hI z y hyz]

/-- **Curtis–Hedlund–Lyndon theorem, one-sided.** For a finite discrete alphabet
{lit}`A` and a discrete alphabet {lit}`B`, a map {lit}`f : (ℕ → A) → (ℕ → B)` is a
one-sided sliding block code if and only if it is continuous and commutes with
every shift. -/
theorem curtis_hedlund_lyndon [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] (f : (ℕ → A) → (ℕ → B)) :
    (∃ (r : ℕ) (φ : (Fin (r + 1) → A) → B), ∀ x j, f x j = φ fun k => x (j + k)) ↔
      Continuous f ∧ ∀ g x, f (shift g x) = shift g (f x) := by
  constructor
  · rintro ⟨r, φ, h⟩
    refine ⟨continuous_pi fun j => ?_, fun g x => funext fun j => ?_⟩
    · have : (fun x : ℕ → A => f x j) = φ ∘ fun x k => x (j + (k : ℕ)) := funext (h · j)
      rw [this]
      exact continuous_of_discreteTopology.comp (continuous_pi fun k => continuous_apply _)
    · simp only [shift_apply, h, Nat.add_assoc]
  · rintro ⟨hcont, hcomm⟩
    obtain ⟨S, hS⟩ := exists_finset_uniform (fun x => f x 0) ((continuous_apply 0).comp hcont)
    let r := S.sup id
    have hr : ∀ i ∈ S, i ≤ r := fun i hi => Finset.le_sup (f := id) hi
    let E : (Fin (r + 1) → A) → ℕ → A := fun w n =>
      if h : n ≤ r then w ⟨n, Nat.lt_succ_of_le h⟩ else w ⟨0, Nat.succ_pos r⟩
    refine ⟨r, fun w => f (E w) 0, fun x j => ?_⟩
    have hj : f x j = f (shift j x) 0 := by
      have := congrFun (hcomm j x) 0
      simpa using this.symm
    rw [hj]
    refine hS _ _ fun i hi => ?_
    simp [E, hr i hi]

/-- Every continuous shift-commuting self-map of a finite-alphabet configuration
space is the global map of a one-sided cellular automaton. -/
theorem exists_oneSidedCA [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (f : (ℕ → A) → (ℕ → A)) (hf : Continuous f) (hs : ∀ g x, f (shift g x) = shift g (f x)) :
    ∃ F : OneSidedCA A, F.global = f := by
  obtain ⟨r, φ, h⟩ := (curtis_hedlund_lyndon f).2 ⟨hf, hs⟩
  exact ⟨⟨r, φ⟩, funext fun x => funext fun j => (h x j).symm⟩

/-! ## Kůrka's notions, on the first coordinates -/

/-- {lit}`x` and {lit}`y` agree on the coordinates {lit}`0, …, n - 1`. -/
def AgreeOn (n : ℕ) (x y : ℕ → A) : Prop := ∀ i < n, x i = y i

/-- {lit}`x` is an equicontinuity point of {lit}`f`: for every window, points close
enough to {lit}`x` keep their whole orbit equal to the orbit of {lit}`x` on that window. -/
def IsEquicontinuityPoint (f : (ℕ → A) → (ℕ → A)) (x : ℕ → A) : Prop :=
  ∀ m, ∃ n, ∀ y, AgreeOn n x y → ∀ t, AgreeOn m (f^[t] x) (f^[t] y)

/-- {lit}`f` is sensitive: there is a window such that every point has points
arbitrarily close to it whose orbit eventually differs from its own on that window. -/
def Sensitive (f : (ℕ → A) → (ℕ → A)) : Prop :=
  ∃ m, ∀ x n, ∃ y, AgreeOn n x y ∧ ∃ t, ¬ AgreeOn m (f^[t] x) (f^[t] y)

/-- {lit}`f` is positively expansive: there is a window on which any two distinct
orbits eventually differ. -/
def PositivelyExpansive (f : (ℕ → A) → (ℕ → A)) : Prop :=
  ∃ m, ∀ x y, x ≠ y → ∃ t, ¬ AgreeOn m (f^[t] x) (f^[t] y)

/-- {lit}`w` is a blocking word for {lit}`f` relative to {lit}`Y`, freezing the
{lit}`m ≥ 1` columns {lit}`p, …, p + m - 1`: any two points of {lit}`Y` that start
with {lit}`w` have equal orbits on those columns. With {lit}`Y = Set.univ` this is
Kůrka's blocking word, placed at position 0 (the shift makes the position irrelevant). -/
def IsBlockingOn (f : (ℕ → A) → (ℕ → A)) (Y : Set (ℕ → A)) (w : List A) (p m : ℕ) : Prop :=
  0 < m ∧ ∀ x ∈ Y, ∀ y ∈ Y, (∀ k (hk : k < w.length), x k = w[k] ∧ y k = w[k]) →
    ∀ t, ∀ i < m, f^[t] x (p + i) = f^[t] y (p + i)

/-- {lit}`x` is an equicontinuity point of {lit}`f` relative to {lit}`Y`: as
{lit}`IsEquicontinuityPoint`, comparing only with points of {lit}`Y`. -/
def IsEquicontinuityPointOn (f : (ℕ → A) → (ℕ → A)) (Y : Set (ℕ → A)) (x : ℕ → A) : Prop :=
  ∀ m, ∃ n, ∀ y ∈ Y, AgreeOn n x y → ∀ t, AgreeOn m (f^[t] x) (f^[t] y)

/-- {lit}`f` is sensitive relative to {lit}`Y`: as {lit}`Sensitive`, with both points in
{lit}`Y`. -/
def SensitiveOn (f : (ℕ → A) → (ℕ → A)) (Y : Set (ℕ → A)) : Prop :=
  ∃ m, ∀ x ∈ Y, ∀ n, ∃ y ∈ Y, AgreeOn n x y ∧ ∃ t, ¬ AgreeOn m (f^[t] x) (f^[t] y)

/-- A map sensitive relative to {lit}`Y` has no equicontinuity points relative to
{lit}`Y` in {lit}`Y`. -/
theorem SensitiveOn.not_isEquicontinuityPointOn {f : (ℕ → A) → (ℕ → A)} {Y : Set (ℕ → A)}
    (hf : SensitiveOn f Y) {x : ℕ → A} (hx : x ∈ Y) : ¬ IsEquicontinuityPointOn f Y x := by
  intro he
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := he m
  obtain ⟨y, hy, hxy, t, ht⟩ := hm x hx n
  exact ht (hn y hy hxy t)

/-- A blocking word on the whole space. -/
def IsBlocking (f : (ℕ → A) → (ℕ → A)) (w : List A) (p m : ℕ) : Prop :=
  IsBlockingOn f Set.univ w p m

/-- A sensitive map has no equicontinuity points. -/
theorem Sensitive.not_isEquicontinuityPoint {f : (ℕ → A) → (ℕ → A)} (hf : Sensitive f)
    (x : ℕ → A) : ¬ IsEquicontinuityPoint f x := by
  intro hx
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hx m
  obtain ⟨y, hxy, t, ht⟩ := hm x n
  exact ht (hn y hxy t)

/-- A positively expansive map has no equicontinuity point at which a different
point of the space accumulates; in particular none, if every cylinder has two points. -/
theorem PositivelyExpansive.not_isEquicontinuityPoint {f : (ℕ → A) → (ℕ → A)}
    (hf : PositivelyExpansive f) (x : ℕ → A) (hx : ∀ n, ∃ y, y ≠ x ∧ AgreeOn n x y) :
    ¬ IsEquicontinuityPoint f x := by
  intro he
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := he m
  obtain ⟨y, hyx, hxy⟩ := hx n
  obtain ⟨t, ht⟩ := hm x y (Ne.symm hyx)
  exact ht (hn y hxy t)

end Tessella.Dynamics
