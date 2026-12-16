module

public import Tessella.Exact.Tilings.Periodic.Spec
public import Tessella.Exact.Tilings.Periodic.Generator
public import Tessella.Proofs.Core.Algebra.QuadraticInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Parametric truncated-square edges

The two polygons are the cut square and the diamond at the cell's origin.
This models the nonzero-cut branch of the renderer; the zero-cut branch is a
single square, not an octagon and a collapsed diamond.
-/

public section

namespace Tessella.Proofs.TruncatedSquare

open Tessella.Exact

abbrev sides (t : Fin 2) : Nat := if t.val = 0 then 8 else 4

@[expose] noncomputable def vertex (a c : ℝ) (t : Fin 2) : Fin (sides t) → ℂ :=
  match t with
  | 0 => ![⟨c, 0⟩, ⟨a - c, 0⟩, ⟨a, c⟩, ⟨a, a - c⟩,
           ⟨a - c, a⟩, ⟨c, a⟩, ⟨0, a - c⟩, ⟨0, c⟩]
  | 1 => ![⟨c, 0⟩, ⟨0, c⟩, ⟨-c, 0⟩, ⟨0, -c⟩]

@[expose] noncomputable def tileVertex (a c : ℝ) (i j : ℤ)
    (t : Fin 2) (e : Fin (sides t)) : ℂ :=
  vertex a c t e + ⟨(i : ℝ) * a, (j : ℝ) * a⟩

@[expose] def next (t : Fin 2) (e : Fin (sides t)) : Fin (sides t) :=
  ⟨(e.val + 1) % sides t, Nat.mod_lt _ (by fin_cases t <;> decide)⟩

local macro "finish_edge" : tactic =>
  `(tactic| first
    | (left; omega)
    | (right; left; omega)
    | (right; right; decide)
    | (apply Complex.ext <;>
        simp [tileVertex, vertex, next, sides, Fin.isValue] <;> push_cast <;> ring))

/-- Every directed edge has a reversed partner belonging to another tile.
No inequality hypotheses are needed for the endpoint equalities. -/
theorem infinite_edge_partners (a c : ℝ) (i j : ℤ)
    (t : Fin 2) (e : Fin (sides t)) :
    ∃ (i' j' : ℤ) (t' : Fin 2) (e' : Fin (sides t')),
      (i' ≠ i ∨ j' ≠ j ∨ t' ≠ t) ∧
      tileVertex a c i' j' t' e' = tileVertex a c i j t (next t e) ∧
      tileVertex a c i' j' t' (next t' e') = tileVertex a c i j t e := by
  fin_cases t <;> fin_cases e
  case «0».«0» => refine ⟨i, j - 1, 0, 4, ?_, ?_, ?_⟩ <;> finish_edge
  case «0».«1» => refine ⟨i + 1, j, 1, 1, ?_, ?_, ?_⟩ <;> finish_edge
  case «0».«2» => refine ⟨i + 1, j, 0, 6, ?_, ?_, ?_⟩ <;> finish_edge
  case «0».«3» => refine ⟨i + 1, j + 1, 1, 2, ?_, ?_, ?_⟩ <;> finish_edge
  case «0».«4» => refine ⟨i, j + 1, 0, 0, ?_, ?_, ?_⟩ <;> finish_edge
  case «0».«5» => refine ⟨i, j + 1, 1, 3, ?_, ?_, ?_⟩ <;> finish_edge
  case «0».«6» => refine ⟨i - 1, j, 0, 2, ?_, ?_, ?_⟩ <;> finish_edge
  case «0».«7» => refine ⟨i, j, 1, 0, ?_, ?_, ?_⟩ <;> finish_edge
  case «1».«0» => refine ⟨i, j, 0, 7, ?_, ?_, ?_⟩ <;> finish_edge
  case «1».«1» => refine ⟨i - 1, j, 0, 1, ?_, ?_, ?_⟩ <;> finish_edge
  case «1».«2» => refine ⟨i - 1, j - 1, 0, 3, ?_, ?_, ?_⟩ <;> finish_edge
  case «1».«3» => refine ⟨i, j - 1, 0, 5, ?_, ?_, ?_⟩ <;> finish_edge

/-- Every consecutive pair of edges makes a strict left turn for a proper
cut, so neither polygon has a zero-length edge or a collinear corner. -/
theorem strict_turns (a c : ℝ) (hc : 0 < c) (hcut : 2 * c < a)
    (t : Fin 2) (e : Fin (sides t)) :
    let p := vertex a c t e
    let q := vertex a c t (next t e)
    let r := vertex a c t (next t (next t e))
    (q - p).re * (r - q).im - (q - p).im * (r - q).re > 0 := by
  fin_cases t <;> fin_cases e <;>
    simp [vertex, next, sides, Fin.isValue, Complex.sub_re, Complex.sub_im] <;> nlinarith

/-- Signed double area from the shoelace formula. -/
noncomputable def signedArea2 (a c : ℝ) (t : Fin 2) : ℝ :=
  ∑ e : Fin (sides t),
    ((vertex a c t e).re * (vertex a c t (next t e)).im -
      (vertex a c t e).im * (vertex a c t (next t e)).re)

theorem signedArea2_pos (a c : ℝ) (hc : 0 < c) (hcut : 2 * c < a)
    (t : Fin 2) : 0 < signedArea2 a c t := by
  fin_cases t <;>
    simp [signedArea2, vertex, next, sides, Fin.sum_univ_succ, Fin.isValue] <;>
    nlinarith [sq_nonneg (a - 2 * c), sq_nonneg c]

/-- The renderer's cut formula stays strictly between zero and half a cell
throughout its nonzero parameter range. -/
theorem cut_bounds (a t : ℝ) (ha : 0 < a) (ht : 0 < t) (ht1 : t ≤ 1) :
    0 < t * (a / (2 + √2)) ∧ 2 * (t * (a / (2 + √2))) < a := by
  have hs : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hd : 0 < 2 + √(2 : ℝ) := by linarith
  constructor
  · positivity
  · have h : 2 * t * a < a * (2 + √(2 : ℝ)) := by nlinarith
    have h' : (2 * t * a) / (2 + √(2 : ℝ)) < a := (div_lt_iff₀ hd).2 h
    convert h' using 1
    ring

/-- The renderer's cut-square operations over exact reals. -/
noncomputable def realOps : PeriodicGenerator.CutSquareOps ℝ :=
  ⟨0, 2, √2, (· + ·), (· - ·), (· * ·), (· / ·), Neg.neg⟩

/-- Exact-real instance of the same generic cell constructor used by the
periodic CPU and shader generators. -/
@[expose] noncomputable def rendererCell (size level : ℝ) :=
  PeriodicGenerator.cutSquareCell realOps size level

/-- The generic renderer constructor returns the same cut-square vertices,
in the same order, as {name}`vertex`. -/
theorem rendererCell_eq (size level : ℝ) :
    rendererCell size level =
      (size * 2, level * (size * 2 / (2 + √2)),
        #[(0, Array.ofFn fun e : Fin (sides 0) =>
            Complex.equivRealProd
              (vertex (size * 2) (level * (size * 2 / (2 + √2))) 0 e)),
          (1, Array.ofFn fun e : Fin (sides 1) =>
            Complex.equivRealProd
              (vertex (size * 2) (level * (size * 2 / (2 + √2))) 1 e))]) := by
  simp [rendererCell, realOps, PeriodicGenerator.cutSquareCell, vertex,
    sides, Complex.equivRealProd, Fin.isValue]
  constructor
  · apply Array.ext
    · simp
    · intro i hi₁ hi₂
      have hi : i < 8 := by simpa using hi₁
      interval_cases i <;>
        simp [Array.getElem_ofFn, Fin.isValue]
  · apply Array.ext
    · simp
    · intro i hi₁ hi₂
      have hi : i < 4 := by simpa using hi₁
      interval_cases i <;>
        simp [Array.getElem_ofFn, Fin.isValue]

/-- The exact renderer cut is proper throughout its nonzero slider range,
including the endpoint {lean}`level = 1`. -/
theorem rendererCell_proper_cut (size level : ℝ) (hsize : 0 < size)
    (hlevel : 0 < level) (hlevel1 : level ≤ 1) :
    0 < (rendererCell size level).2.1 ∧
      2 * (rendererCell size level).2.1 < (rendererCell size level).1 := by
  rw [rendererCell_eq]
  have hcut := cut_bounds (size * 2) level (by positivity) hlevel hlevel1
  simpa [mul_comm] using hcut

theorem regular_cut : (1 : ℝ) * ((2 + √2) / (2 + √2)) = 1 := by
  have hd : (2 : ℝ) + √2 ≠ 0 := by positivity
  simp [hd]

/-- At the regular cut, the parametric cell has exactly the vertices in the
existing exact 4.8.8 specification, embedded in {lean}`ℂ`. -/
theorem regular_vertex (t : Fin 2) (e : Fin (sides t)) :
    vertex (2 + √2) 1 t e =
      Tessella.Exact.PointQ.toComplex 1
        Tessella.Exact.truncatedSquareSpec.cellTiles[t.val]!.vertices[e.val]! := by
  fin_cases t <;> fin_cases e <;>
    simp [vertex, sides, Fin.isValue, Tessella.Exact.truncatedSquareSpec,
      Tessella.Exact.p2, Tessella.Exact.q2, Tessella.Exact.PointQ.toComplex,
      Tessella.Exact.QuadraticInt.toReal] <;> ring

/-- The renderer's zero-cut branch is the ordinary square cell. -/
@[expose] noncomputable def squareVertex (a : ℝ) : Fin 4 → ℂ :=
  ![⟨0, 0⟩, ⟨a, 0⟩, ⟨a, a⟩, ⟨0, a⟩]

theorem square_vertex (e : Fin 4) :
    squareVertex 1 e =
      Tessella.Exact.PointQ.toComplex 1
        Tessella.Exact.squareSpec.cellTiles[0]!.vertices[e.val]! := by
  fin_cases e <;>
    simp [squareVertex, Tessella.Exact.squareSpec, Tessella.Exact.p2, Tessella.Exact.q2,
      Tessella.Exact.PointQ.toComplex, Tessella.Exact.QuadraticInt.toReal]

/-- At zero cut the octagon repeats the four square corners; the renderer
therefore emits the square directly instead of retaining repeated vertices. -/
theorem zero_cut_octagon (a : ℝ) (e : Fin 8) :
    vertex a 0 0 e =
      squareVertex a ⟨((e.val + 1) / 2) % 4, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases e <;> simp [vertex, squareVertex, Fin.isValue]

theorem zero_cut_diamond (a : ℝ) (e : Fin 4) : vertex a 0 1 e = 0 := by
  fin_cases e <;> apply Complex.ext <;> simp [vertex, Fin.isValue]

/-- The regular-cut model and the exact specification also use the same
lattice translations. -/
theorem regular_offset (i j : ℤ) :
    Tessella.Exact.PointQ.toComplex 1
        (Tessella.Exact.truncatedSquareSpec.cellOffset i j) =
      ⟨(i : ℝ) * (2 + √2), (j : ℝ) * (2 + √2)⟩ := by
  rw [Tessella.Exact.PeriodicSpec.cellOffset, Tessella.Exact.PointQ.toComplex_add]
  apply Complex.ext <;>
    simp [Tessella.Exact.truncatedSquareSpec, Tessella.Exact.p2, Tessella.Exact.q2,
      Tessella.Exact.PointQ.toComplex, Tessella.Exact.PointQ.scale,
      Tessella.Exact.QuadraticInt.toReal, Tessella.Exact.QuadraticInt.scale] <;>
    ring

end Tessella.Proofs.TruncatedSquare
