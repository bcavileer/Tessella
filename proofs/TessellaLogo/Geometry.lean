module

public import TessellaExact.Icosians
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic

/-!
# Exact icosahedral geometry for the Tessella platform emblem

All model coordinates lie in `ZPhi`; only the final SVG projection is floating
point. Edges and faces are derived from exact squared distances, not hand-drawn.
-/

public section

namespace TessellaLogo

open TessellaExact

abbrev Phi := ZPhi

def phi : Phi := ZPhi.phi

def qint (n : Int) : Phi := ZPhi.ofInt n

structure Vec3 where
  x : Phi
  y : Phi
  z : Phi
  deriving DecidableEq, Repr, Inhabited

namespace Vec3

def add (p q : Vec3) : Vec3 := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩

def neg (p : Vec3) : Vec3 := ⟨-p.x, -p.y, -p.z⟩

def sub (p q : Vec3) : Vec3 := add p (neg q)

def dot (p q : Vec3) : Phi := p.x * q.x + p.y * q.y + p.z * q.z

def cross (p q : Vec3) : Vec3 :=
  ⟨p.y * q.z - p.z * q.y, p.z * q.x - p.x * q.z, p.x * q.y - p.y * q.x⟩

def normSq (p : Vec3) : Phi := dot p p

def scale (a : Phi) (p : Vec3) : Vec3 := ⟨a * p.x, a * p.y, a * p.z⟩

end Vec3

instance : Add Vec3 := ⟨Vec3.add⟩
instance : Neg Vec3 := ⟨Vec3.neg⟩
instance : Sub Vec3 := ⟨Vec3.sub⟩

def vertices : List Vec3 :=
  [ ⟨0, qint 1, phi⟩
  , ⟨0, qint 1, -phi⟩
  , ⟨0, qint (-1), phi⟩
  , ⟨0, qint (-1), -phi⟩
  , ⟨qint 1, phi, 0⟩
  , ⟨qint 1, -phi, 0⟩
  , ⟨qint (-1), phi, 0⟩
  , ⟨qint (-1), -phi, 0⟩
  , ⟨phi, 0, qint 1⟩
  , ⟨phi, 0, qint (-1)⟩
  , ⟨-phi, 0, qint 1⟩
  , ⟨-phi, 0, qint (-1)⟩ ]

def vertexAt (i : Nat) : Vec3 := (vertices[i]?).getD default

def edgeLengthSq : Phi := qint 4

def verticesAdjacent (i j : Nat) : Bool :=
  i < 12 && j < 12 &&
    (Vec3.normSq (vertexAt i - vertexAt j) == edgeLengthSq)

def isEdge (i j : Nat) : Bool :=
  i < j && verticesAdjacent i j

def edgePairsFrom (i : Fin 12) : List (Fin 12 × Fin 12) :=
  (List.finRange 12).filterMap fun j =>
    if i.val < j.val && isEdge i.val j.val then some (i, j) else none

def edges : List (Fin 12 × Fin 12) :=
  (List.finRange 12).flatMap edgePairsFrom

def isFace (i j k : Nat) : Bool :=
  i < j && j < k && isEdge i j && isEdge j k && isEdge i k

def facesFromPair (i j : Fin 12) : List (Fin 12 × Fin 12 × Fin 12) :=
  (List.finRange 12).filterMap fun k =>
    if isFace i.val j.val k.val then some (i, j, k) else none

def facesFromVertex (i : Fin 12) : List (Fin 12 × Fin 12 × Fin 12) :=
  (List.finRange 12).flatMap fun j =>
    if i.val < j.val then facesFromPair i j else []

def faces : List (Fin 12 × Fin 12 × Fin 12) :=
  (List.finRange 12).flatMap facesFromVertex

def facePoints (f : Fin 12 × Fin 12 × Fin 12) : Vec3 × Vec3 × Vec3 :=
  (vertexAt f.1.val, vertexAt f.2.1.val, vertexAt f.2.2.val)

def faceNormal (f : Fin 12 × Fin 12 × Fin 12) : Vec3 :=
  let (a, b, c) := facePoints f
  Vec3.cross (b - a) (c - a)

def faceCenter (f : Fin 12 × Fin 12 × Fin 12) : Vec3 :=
  let (a, b, c) := facePoints f
  a + b + c

def faceHasEdge (f : Fin 12 × Fin 12 × Fin 12) (i j : Nat) : Bool :=
  let (a, b, c) := (f.1.val, f.2.1.val, f.2.2.val)
  (a == i && b == j) || (a == j && b == i) ||
    (b == i && c == j) || (b == j && c == i) ||
    (a == i && c == j) || (a == j && c == i)

def edgeFaceCount (i j : Nat) : Nat :=
  (faces.filter fun f => faceHasEdge f i j).length

theorem vertex_count : vertices.length = 12 := by decide

def vecEqb (p q : Vec3) : Bool :=
  p.x == q.x && p.y == q.y && p.z == q.z

theorem vertices_pairwise_distinct :
    ∀ i ∈ List.range 12, ∀ j ∈ List.range 12, i < j →
      vecEqb (vertexAt i) (vertexAt j) = false := by decide +kernel

theorem edge_count : edges.length = 30 := by decide +kernel

theorem edges_nodup : edges.Nodup := by decide +kernel

theorem face_count : faces.length = 20 := by decide +kernel

theorem faces_nodup : faces.Nodup := by decide +kernel

theorem every_edge_is_in_two_faces :
    ∀ e ∈ edges, edgeFaceCount e.1.val e.2.val = 2 := by decide +kernel

def rectangleIndices : List (List Nat) :=
  [[0, 1, 3, 2], [4, 5, 7, 6], [8, 9, 11, 10]]

def rectangleCorners : List Nat := rectangleIndices.flatten

theorem golden_rectangles_partition_vertices :
    rectangleCorners.Nodup ∧ ∀ i ∈ List.range 12, i ∈ rectangleCorners := by decide +kernel

def rectangleSideSq (r : List Nat) : List Phi :=
  (List.range 4).map fun i =>
    let a := (r[i]?).getD 0
    let b := (r[(i + 1) % 4]?).getD 0
    Vec3.normSq (vertexAt a - vertexAt b)

def goldenRectangleSideSquares : List (List Phi) :=
  rectangleIndices.map rectangleSideSq

def shortSideSq : Phi := qint 4

def longSideSq : Phi := qint 4 * phi * phi

def goldenRectanglesAspectCheck : Bool :=
  goldenRectangleSideSquares ==
    [[longSideSq, shortSideSq, longSideSq, shortSideSq],
     [longSideSq, shortSideSq, longSideSq, shortSideSq],
     [shortSideSq, longSideSq, shortSideSq, longSideSq]]

theorem golden_rectangles_have_exact_aspect_squares :
    goldenRectanglesAspectCheck = true := by decide +kernel

/-- Normals of the planes containing the three golden rectangles, in `rectangleIndices` order. -/
def rectangleNormals : List Vec3 :=
  [⟨qint 1, 0, 0⟩, ⟨0, 0, qint 1⟩, ⟨0, qint 1, 0⟩]

def goldenRectanglesInPerpendicularPlanes : Bool :=
  (rectangleIndices.zip rectangleNormals).all (fun (r, n) =>
      r.all fun i => Vec3.dot (vertexAt i) n == qint 0) &&
    (List.range 3).all fun i => (List.range 3).all fun j =>
      i == j || Vec3.dot (rectangleNormals.getD i default) (rectangleNormals.getD j default) ==
        qint 0

theorem golden_rectangles_lie_in_perpendicular_planes :
    goldenRectanglesInPerpendicularPlanes = true := by decide +kernel

noncomputable def zPhiToReal (x : Phi) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.goldenRatio

theorem zPhiToReal_eq (x : Phi) :
    zPhiToReal x =
      (((2 * x.a + x.b : Int) : ℝ) + (x.b : ℝ) * Real.sqrt 5) / 2 := by
  simp [zPhiToReal, Real.goldenRatio]
  ring

def normInteger (x : Phi) : Int := x.a * x.a + x.a * x.b - x.b * x.b

noncomputable def zPhiConjugateToReal (x : Phi) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.goldenConj

theorem zPhi_norm_identity (x : Phi) :
    zPhiToReal x * zPhiConjugateToReal x = (normInteger x : ℝ) := by
  unfold zPhiToReal zPhiConjugateToReal normInteger
  rw [← Real.one_sub_goldenConj]
  push_cast
  nlinarith [Real.goldenRatio_sq]

def isPositive (x : Phi) : Bool :=
  if x.b = 0 then decide (0 < x.a)
  else if 0 < x.b then
    if 0 ≤ x.a then true else decide (normInteger x < 0)
  else if x.a ≤ 0 then false else decide (0 < normInteger x)

theorem isPositive_correct (x : Phi) : isPositive x = true ↔ 0 < zPhiToReal x := by
  have hψ : Real.goldenConj < 0 := by
    rw [← Real.one_sub_goldenConj]
    linarith [Real.one_lt_goldenRatio]
  by_cases hb0 : x.b = 0
  · simp [isPositive, hb0, zPhiToReal]
  · by_cases hbPos : 0 < x.b
    · by_cases haNonneg : 0 ≤ x.a
      · have hReal : 0 < zPhiToReal x := by
          unfold zPhiToReal
          have ha : 0 ≤ (x.a : ℝ) := by exact_mod_cast haNonneg
          have hb : 0 < (x.b : ℝ) := by exact_mod_cast hbPos
          positivity
        simpa [isPositive, hb0, hbPos, haNonneg] using hReal
      · have haNeg : x.a < 0 := lt_of_not_ge haNonneg
        have hConj : zPhiConjugateToReal x < 0 := by
          unfold zPhiConjugateToReal
          have ha : (x.a : ℝ) < 0 := by exact_mod_cast haNeg
          have hb : 0 < (x.b : ℝ) := by exact_mod_cast hbPos
          exact add_neg_of_neg_of_nonpos ha (le_of_lt (mul_neg_of_pos_of_neg hb hψ))
        have hNormSign :
            0 < zPhiToReal x ↔ (normInteger x : ℝ) < 0 := by
          rw [← zPhi_norm_identity]
          constructor
          · intro h
            exact mul_neg_of_pos_of_neg h hConj
          · intro h
            rcases mul_neg_iff.mp h with ⟨hpos, _⟩ | ⟨_, hConjPos⟩
            · exact hpos
            · exact (not_lt_of_ge (le_of_lt hConj) hConjPos).elim
        have hCast : normInteger x < 0 ↔ (normInteger x : ℝ) < 0 := by
          norm_cast
        have hSign := hCast.trans hNormSign.symm
        simpa [isPositive, hb0, hbPos, haNonneg] using hSign
    · have hbNeg : x.b < 0 := by omega
      by_cases haNonpos : x.a ≤ 0
      · have hNotReal : ¬ 0 < zPhiToReal x := by
          unfold zPhiToReal
          have ha : (x.a : ℝ) ≤ 0 := by exact_mod_cast haNonpos
          have hb : (x.b : ℝ) < 0 := by exact_mod_cast hbNeg
          have hterm : (x.b : ℝ) * Real.goldenRatio < 0 :=
            mul_neg_of_neg_of_pos hb Real.goldenRatio_pos
          linarith
        simpa [isPositive, hb0, hbPos, haNonpos] using hNotReal
      · have haPos : 0 < x.a := lt_of_not_ge haNonpos
        have hConj : 0 < zPhiConjugateToReal x := by
          unfold zPhiConjugateToReal
          have ha : 0 < (x.a : ℝ) := by exact_mod_cast haPos
          have hb : (x.b : ℝ) < 0 := by exact_mod_cast hbNeg
          exact add_pos_of_pos_of_nonneg ha (le_of_lt (mul_pos_of_neg_of_neg hb hψ))
        have hNormSign :
            0 < zPhiToReal x ↔ 0 < (normInteger x : ℝ) := by
          rw [← zPhi_norm_identity]
          constructor
          · intro h
            exact mul_pos h hConj
          · intro h
            rcases mul_pos_iff.mp h with ⟨hpos, _⟩ | ⟨_, hbad⟩
            · exact hpos
            · exact (not_lt_of_ge (le_of_lt hConj) hbad).elim
        have hCast : 0 < normInteger x ↔ 0 < (normInteger x : ℝ) := by
          norm_cast
        have hSign := hCast.trans hNormSign.symm
        simpa [isPositive, hb0, hbPos, haNonpos] using hSign

abbrev Face := Fin 12 × Fin 12 × Fin 12
abbrev Edge := Fin 12 × Fin 12

def antipodeNat : Nat → Nat
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | 4 => 7
  | 5 => 6
  | 6 => 5
  | 7 => 4
  | 8 => 11
  | 9 => 10
  | 10 => 9
  | 11 => 8
  | _ => 0

def canonicalPair (i j : Nat) : Nat × Nat :=
  if i < j then (i, j) else (j, i)

def pairLexLess (p q : Nat × Nat) : Bool :=
  p.1 < q.1 || (p.1 == q.1 && p.2 < q.2)

def oppositeEdgeNumber (e : Edge) : Nat × Nat :=
  canonicalPair (antipodeNat e.1.val) (antipodeNat e.2.val)

def oppositeEdgePairs : List ((Nat × Nat) × (Nat × Nat)) :=
  edges.filterMap fun e =>
    let p := (e.1.val, e.2.val)
    let q := oppositeEdgeNumber e
    if pairLexLess p q then some (p, q) else none

def oppositeEdgeAxes : List Vec3 :=
  oppositeEdgePairs.map fun pair => vertexAt pair.1.1 + vertexAt pair.1.2

def oppositeAxisAt (i : Nat) : Vec3 := (oppositeEdgeAxes[i]?).getD default

theorem opposite_edge_pairs_count : oppositeEdgePairs.length = 15 := by decide +kernel

def oppositeEdgeNumberList : List (Nat × Nat) :=
  oppositeEdgePairs.flatMap fun p => [p.1, p.2]

theorem opposite_edge_pairs_are_disjoint :
    oppositeEdgeNumberList.length = 30 ∧ oppositeEdgeNumberList.Nodup := by decide +kernel

def orthogonalAxes (i j k : Nat) : Bool :=
  i < j && j < k &&
    Vec3.dot (oppositeAxisAt i) (oppositeAxisAt j) == qint 0 &&
    Vec3.dot (oppositeAxisAt i) (oppositeAxisAt k) == qint 0 &&
    Vec3.dot (oppositeAxisAt j) (oppositeAxisAt k) == qint 0

def orthogonalTriadsFromPair (i j : Nat) : List (Nat × Nat × Nat) :=
  (List.range 15).filterMap fun k =>
    if orthogonalAxes i j k then some (i, j, k) else none

def orthogonalTriadsFromAxis (i : Nat) : List (Nat × Nat × Nat) :=
  (List.range 15).flatMap fun j =>
    if i < j then orthogonalTriadsFromPair i j else []

def orthogonalTriads : List (Nat × Nat × Nat) :=
  (List.range 15).flatMap orthogonalTriadsFromAxis

def triadContains (i : Nat) (t : Nat × Nat × Nat) : Bool :=
  i == t.1 || i == t.2.1 || i == t.2.2

def octahedronAxisOccurrenceCount (i : Nat) : Nat :=
  (orthogonalTriads.filter fun t => triadContains i t).length

def octahedraPartitionAxesCheck : Bool :=
  (List.range 15).all fun i => octahedronAxisOccurrenceCount i == 1

def octahedronAxesHaveEqualNormCheck : Bool :=
  orthogonalTriads.all fun t =>
    Vec3.normSq (oppositeAxisAt t.1) == Vec3.normSq (oppositeAxisAt t.2.1) &&
      Vec3.normSq (oppositeAxisAt t.1) == Vec3.normSq (oppositeAxisAt t.2.2)

def octahedraOrthogonalityCheck : Bool :=
  orthogonalTriads.all fun t =>
    Vec3.dot (oppositeAxisAt t.1) (oppositeAxisAt t.2.1) == qint 0 &&
      Vec3.dot (oppositeAxisAt t.1) (oppositeAxisAt t.2.2) == qint 0 &&
      Vec3.dot (oppositeAxisAt t.2.1) (oppositeAxisAt t.2.2) == qint 0

theorem five_octahedra : orthogonalTriads.length = 5 := by decide +kernel

theorem five_octahedra_partition_midpoint_axes : octahedraPartitionAxesCheck = true := by
  decide +kernel

theorem octahedra_axes_have_equal_norm : octahedronAxesHaveEqualNormCheck = true := by
  decide +kernel

theorem octahedra_axes_are_pairwise_orthogonal : octahedraOrthogonalityCheck = true := by
  decide +kernel

def pentagonalRings : List (List Nat) :=
  [[2, 8, 4, 6, 10], [1, 11, 7, 5, 9]]

def ringHasFiveEdges (ring : List Nat) : Bool :=
  ring.length == 5 &&
    (List.range ring.length).all fun i =>
      let a := (ring[i]?).getD 0
      let b := (ring[(i + 1) % ring.length]?).getD 0
      verticesAdjacent a b

def ringHasConstantAxialPosition (ring : List Nat) (target : Phi) : Bool :=
  ring.all fun i => Vec3.dot (vertexAt i) (vertexAt 0) == target

def pentagonalCrownsCheck : Bool :=
  ringHasFiveEdges (pentagonalRings.getD 0 []) &&
    ringHasFiveEdges (pentagonalRings.getD 1 []) &&
    ringHasConstantAxialPosition (pentagonalRings.getD 0 []) phi &&
    ringHasConstantAxialPosition (pentagonalRings.getD 1 []) (-phi)

theorem pentagonal_crowns_are_exact : pentagonalCrownsCheck = true := by decide +kernel

def facesShareEdge (f g : Face) : Bool :=
  edges.any fun e =>
    faceHasEdge f e.1.val e.2.val && faceHasEdge g e.1.val e.2.val

def faceAt (i : Nat) : Face := (faces[i]?).getD default

def dualEdgesFrom (i : Nat) : List (Nat × Nat) :=
  (List.range 20).filterMap fun j =>
    if i < j && facesShareEdge (faceAt i) (faceAt j) then
      some (i, j)
    else none

def dualEdges : List (Nat × Nat) :=
  (List.range 20).flatMap dualEdgesFrom

def dualVertexAt (i : Nat) : Vec3 := faceCenter (faceAt i)

def dualDegree (i : Nat) : Nat :=
  (dualEdges.filter fun e => e.1 == i || e.2 == i).length

def dualEdgeLengthsCheck : Bool :=
  match dualEdges with
  | [] => false
  | e :: _ =>
    let firstLength := Vec3.normSq (dualVertexAt e.1 - dualVertexAt e.2)
    dualEdges.all fun edge =>
      Vec3.normSq (dualVertexAt edge.1 - dualVertexAt edge.2) == firstLength

def dualVerticesHaveEqualRadiusCheck : Bool :=
  (List.range 20).all fun i =>
    Vec3.normSq (dualVertexAt i) == Vec3.normSq (dualVertexAt 0)

def dualDegreeCheck : Bool := (List.range 20).all fun i => dualDegree i == 3

theorem dodecahedral_dual_edge_count : dualEdges.length = 30 := by decide +kernel

theorem every_dual_vertex_has_degree_three : dualDegreeCheck = true := by decide +kernel

theorem dual_edges_have_exact_equal_lengths : dualEdgeLengthsCheck = true := by decide +kernel

theorem dual_vertices_have_equal_radii : dualVerticesHaveEqualRadiusCheck = true := by
  decide +kernel

def fivefoldDirection : Vec3 := vertexAt 0

def threefoldDirection : Vec3 := ⟨qint 1, qint 1, qint 1⟩

def twofoldDirection : Vec3 := vertexAt 0 + vertexAt 4

def obliqueDirection : Vec3 := ⟨qint 1, qint 2, qint 3⟩

def threefoldFaceCheck : Bool :=
  verticesAdjacent 0 4 && verticesAdjacent 0 8 && verticesAdjacent 4 8 &&
    vecEqb
      (Vec3.cross (vertexAt 4 - vertexAt 0) (vertexAt 8 - vertexAt 0))
      ⟨qint (-2), qint (-2), qint (-2)⟩

theorem threefold_view_is_normal_to_a_real_face : threefoldFaceCheck = true := by
  decide +kernel

def twofoldOppositeEdgeCheck : Bool :=
  verticesAdjacent 0 4 && verticesAdjacent (antipodeNat 0) (antipodeNat 4) &&
    vecEqb
      (vertexAt (antipodeNat 0) + vertexAt (antipodeNat 4))
      (-(vertexAt 0 + vertexAt 4))

theorem twofold_view_uses_opposite_edge_midpoints :
    twofoldOppositeEdgeCheck = true := by decide +kernel

structure View where
  name : String
  direction : Vec3
  deriving Repr

def views : List View :=
  [ ⟨"fivefold", fivefoldDirection⟩
  , ⟨"threefold", threefoldDirection⟩
  , ⟨"twofold", twofoldDirection⟩
  , ⟨"oblique", obliqueDirection⟩ ]

def viewDirectionNonzeroCheck : Bool :=
  views.all fun v => Vec3.normSq v.direction != qint 0

theorem view_directions_are_nonzero : viewDirectionNonzeroCheck = true := by decide +kernel

def faceOutwardNormal (f : Face) : Vec3 :=
  let n := faceNormal f
  if isPositive (Vec3.dot n (faceCenter f)) then n else -n

def faceOrientationCheck : Bool :=
  faces.all fun f => Vec3.dot (faceNormal f) (faceCenter f) != qint 0

theorem every_face_has_a_nonzero_radial_normal : faceOrientationCheck = true := by
  decide +kernel

def faceOutwardCheck : Bool :=
  faces.all fun f => isPositive (Vec3.dot (faceOutwardNormal f) (faceCenter f))

theorem every_face_normal_is_oriented_outward : faceOutwardCheck = true := by
  decide +kernel

def faceFacesView (f : Face) (direction : Vec3) : Bool :=
  isPositive (Vec3.dot (faceOutwardNormal f) direction)

def edgeFacesView (e : Edge) (direction : Vec3) : Bool :=
  faces.any fun f => faceFacesView f direction && faceHasEdge f e.1.val e.2.val

/-- Numbers of faces turned toward, exactly edge-on to, and away from a view direction. -/
def faceSideCounts (direction : Vec3) : Nat × Nat × Nat :=
  let sides := faces.map fun f => Vec3.dot (faceOutwardNormal f) direction
  ((sides.filter isPositive).length, (sides.filter (· == qint 0)).length,
    (sides.filter fun d => isPositive (-d)).length)

/-- The chosen oblique mark shows nine faces, hides nine, and sees two exactly edge-on;
those two project to segments, so they are drawn only through their neighbours' edges. -/
theorem oblique_view_face_sides : faceSideCounts obliqueDirection = (9, 2, 9) := by
  decide +kernel

def frontmostVertex (direction : Vec3) : Nat :=
  ((List.range 11).map (· + 1)).foldl
    (fun best i =>
      if isPositive (Vec3.dot (vertexAt i - vertexAt best) direction) then i else best)
    0

def frontmostVertexCheck (direction : Vec3) : Bool :=
  (List.range 12).all fun i =>
    !(isPositive (Vec3.dot (vertexAt i - vertexAt (frontmostVertex direction)) direction))

def allViewsHaveExactFrontmostVertices : Bool :=
  views.all fun v => frontmostVertexCheck v.direction

theorem each_view_selects_an_exact_frontmost_vertex :
    allViewsHaveExactFrontmostVertices = true := by decide +kernel

end TessellaLogo
