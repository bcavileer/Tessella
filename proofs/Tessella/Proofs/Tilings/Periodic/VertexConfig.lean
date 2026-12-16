module

public import Tessella.Exact.Tilings.Periodic.VertexConfig
public import Tessella.Proofs.Tilings.Periodic.Cover
import Mathlib.Tactic.LinearCombination

/-!
# Complete cyclic vertex configurations

The exact certificate enumerates the unique candidate cell for every base
corner. Cramer's rule proves that every incident corner is enumerated.
-/

public section

namespace Tessella.Exact.PeriodicSpec

variable {d : Int}

private theorem pointCoefficient_add (p q : PointQ d) (k : Fin 4) :
    pointCoefficient (p + q) k = pointCoefficient p k + pointCoefficient q k := by
  fin_cases k <;> rfl

private theorem pointCoefficient_cellOffset (spec : PeriodicSpec d)
    (k : Fin 4) (i j : Int) :
    pointCoefficient (spec.cellOffset i j) k =
      i * pointCoefficient spec.latticeU k + j * pointCoefficient spec.latticeV k := by
  fin_cases k <;> rfl

/-- An incident corner's two cell indices are uniquely recovered by the
integer coefficient rows, without bounding an infinite search. -/
theorem candidateCell_eq (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (hdet : spec.coordinateDet axes ≠ 0) (target source : PointQ d)
    (i j : Int) (h : source + spec.cellOffset i j = target) :
    spec.candidateCell axes target source = (i, j) := by
  have hx := congrArg (fun p => pointCoefficient p axes.1) h
  have hy := congrArg (fun p => pointCoefficient p axes.2) h
  rw [pointCoefficient_add, pointCoefficient_cellOffset] at hx hy
  have hi :
      (pointCoefficient target axes.1 - pointCoefficient source axes.1) *
          pointCoefficient spec.latticeV axes.2 -
        (pointCoefficient target axes.2 - pointCoefficient source axes.2) *
          pointCoefficient spec.latticeV axes.1 =
        i * spec.coordinateDet axes := by
    dsimp [coordinateDet]
    linear_combination pointCoefficient spec.latticeV axes.1 * hy -
      pointCoefficient spec.latticeV axes.2 * hx
  have hj :
      pointCoefficient spec.latticeU axes.1 *
          (pointCoefficient target axes.2 - pointCoefficient source axes.2) -
        pointCoefficient spec.latticeU axes.2 *
          (pointCoefficient target axes.1 - pointCoefficient source axes.1) =
        j * spec.coordinateDet axes := by
    dsimp [coordinateDet]
    linear_combination pointCoefficient spec.latticeU axes.2 * hx -
      pointCoefficient spec.latticeU axes.1 * hy
  simp only [candidateCell, hi, hj, Int.mul_ediv_cancel _ hdet]

/-- The finite candidate list contains precisely all valid incident corners
of the infinite lattice, even for a target outside the base cell. -/
theorem mem_incidentCorners_iff (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (hdet : spec.coordinateDet axes ≠ 0) (target : PointQ d) (c : Corner) :
    c ∈ spec.incidentCorners axes target ↔
      c.tile < spec.cellTiles.size ∧
        c.vertex < spec.cellTiles[c.tile]!.vertices.size ∧ spec.cornerPoint c = target := by
  simp only [incidentCorners, List.mem_filter, beq_iff_eq, List.mem_flatMap,
    List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨t, ht, e, he, hc⟩, hp⟩
    cases hc
    exact ⟨ht, he, hp⟩
  · rintro ⟨ht, he, hp⟩
    refine ⟨⟨c.tile, ht, c.vertex, he, ?_⟩, hp⟩
    have hcell := spec.candidateCell_eq axes hdet target
      spec.cellTiles[c.tile]!.vertices[c.vertex]! c.i c.j hp
    rw [hcell]

/-- A complete, unrepeated, closed CCW fan whose side list is the stated
Archimedean tuple up to cyclic rotation or reversal. -/
def VertexConfiguration (spec : PeriodicSpec d) (target : PointQ d)
    (expected : List Nat) : Prop :=
  ∃ fan : List Corner,
    fan ≠ [] ∧ fan.Nodup ∧
    (∀ c, c ∈ fan ↔ c.tile < spec.cellTiles.size ∧
      c.vertex < spec.cellTiles[c.tile]!.vertices.size ∧ spec.cornerPoint c = target) ∧
    (∃ k, k < expected.length ∧
      ((fan.map fun c => spec.cellTiles[c.tile]!.sides) =
        expected.drop k ++ expected.take k ∨
       (fan.map fun c => spec.cellTiles[c.tile]!.sides) =
        expected.reverse.drop k ++ expected.reverse.take k)) ∧
    spec.fanWraps fan = 1 ∧
    (∀ k, k < fan.length →
      0 < (spec.cornerCross fan[k]!).toReal ∧
        spec.rayHalfPlaneCheck fan[k]! = true ∧
        spec.incoming fan[k]! = spec.outgoing fan[(k + 1) % fan.length]!)

theorem vertexFanCheck_sound (spec : PeriodicSpec d) (hd : 0 < d)
    (axes : CoordinateAxes) (hdet : spec.coordinateDet axes ≠ 0)
    (target : PointQ d) (expected : List Nat)
    (hcheck : spec.vertexFanCheck axes target expected = true) :
    spec.VertexConfiguration target expected := by
  simp only [vertexFanCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, cyclicSides, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨hne, hnodup⟩, hperm⟩, hside⟩, hwrap⟩, hfan⟩ := hcheck
  refine ⟨spec.orderedFan axes target, ?_, hnodup, ?_, hside, hwrap, ?_⟩
  · intro h
    simp [h] at hne
  · intro c
    exact hperm.mem_iff.trans (spec.mem_incidentCorners_iff axes hdet target c)
  · intro k hk
    obtain ⟨⟨hpos, hhalf⟩, heq⟩ := hfan k hk
    exact ⟨QuadraticInt.isPos_sound hd _ hpos, hhalf, heq⟩

/-- A checked base-cell fan is complete in the entire infinite lattice. -/
theorem allVertexFans_base_sound (spec : PeriodicSpec d) (hd : 0 < d)
    (axes : CoordinateAxes) (expected : List Nat)
    (hcheck : spec.allVertexFans axes expected = true) :
    ∀ t, t < spec.cellTiles.size → ∀ e, e < spec.cellTiles[t]!.vertices.size →
      spec.VertexConfiguration spec.cellTiles[t]!.vertices[e]! expected := by
  simp only [allVertexFans, Bool.and_eq_true, bne_iff_ne, List.all_eq_true,
    List.mem_range] at hcheck
  intro t ht e he
  exact spec.vertexFanCheck_sound hd axes hcheck.1 _ expected (hcheck.2 t ht e he)

private def shiftCorner (i j : Int) (c : Corner) : Corner :=
  { c with i := c.i + i, j := c.j + j }

private theorem shiftCorner_injective (i j : Int) :
    Function.Injective (shiftCorner i j) := by
  intro c c' h
  cases c
  cases c'
  simp only [shiftCorner, Corner.mk.injEq] at h ⊢
  omega

private theorem shiftCorner_inverse (i j : Int) (c : Corner) :
    shiftCorner i j (shiftCorner (-i) (-j) c) = c := by
  cases c
  simp [shiftCorner]

private theorem cornerPoint_shift (spec : PeriodicSpec d) (i j : Int) (c : Corner) :
    spec.cornerPoint (shiftCorner i j c) = spec.cornerPoint c + spec.cellOffset i j := by
  simp only [shiftCorner, cornerPoint, cellOffset_add]
  rw [PointQ.add_comm (spec.cellOffset i j) _, ← PointQ.add_assoc]

private theorem point_add_right_cancel (p q r : PointQ d) :
    p + r = q + r ↔ p = q := by
  rcases p with ⟨⟨pa, pb⟩, ⟨pc, pd⟩⟩
  rcases q with ⟨⟨qa, qb⟩, ⟨qc, qd⟩⟩
  rcases r with ⟨⟨ra, rb⟩, ⟨rc, rd⟩⟩
  change PointQ.mk ⟨pa + ra, pb + rb⟩ ⟨pc + rc, pd + rd⟩ =
      PointQ.mk ⟨qa + ra, qb + rb⟩ ⟨qc + rc, qd + rd⟩ ↔
    PointQ.mk ⟨pa, pb⟩ ⟨pc, pd⟩ = PointQ.mk ⟨qa, qb⟩ ⟨qc, qd⟩
  simp

private theorem nodup_shift (i j : Int) {fan : List Corner} (h : fan.Nodup) :
    (fan.map (shiftCorner i j)).Nodup := by
  induction fan with
  | nil => simp
  | cons c fan ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    obtain ⟨c', hc', heq⟩ := List.mem_map.mp hm
    have hc := shiftCorner_injective i j heq
    subst c'
    exact h.1 hc'

private theorem getElem!_shift (fan : List Corner) (i j : Int) (k : Nat)
    (hk : k < fan.length) :
    (fan.map (shiftCorner i j))[k]! = shiftCorner i j fan[k]! := by
  simp [getElem!_pos, hk]

/-- Translating a complete cyclic fan preserves its incidence, cyclic order,
and positive Euclidean turns. -/
theorem vertexConfiguration_translate (spec : PeriodicSpec d)
    (target : PointQ d) (expected : List Nat)
    (h : spec.VertexConfiguration target expected) (i j : Int) :
    spec.VertexConfiguration (target + spec.cellOffset i j) expected := by
  obtain ⟨fan, hne, hnodup, hmem, hside, hwrap, hfan⟩ := h
  refine ⟨fan.map (shiftCorner i j), ?_, nodup_shift i j hnodup, ?_, ?_, ?_, ?_⟩
  · simpa using hne
  · intro c
    constructor
    · rintro hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨ht, he, hp⟩ := (hmem c₀).mp hc₀
      exact ⟨ht, he, by rw [cornerPoint_shift, hp]⟩
    · rintro ⟨ht, he, hp⟩
      let c₀ := shiftCorner (-i) (-j) c
      have hinv : shiftCorner i j c₀ = c := shiftCorner_inverse i j c
      have hp₀ : spec.cornerPoint c₀ = target := by
        apply (point_add_right_cancel _ _ (spec.cellOffset i j)).mp
        rw [← cornerPoint_shift, hinv]
        exact hp
      exact List.mem_map.mpr ⟨c₀, (hmem c₀).mpr ⟨ht, he, hp₀⟩, hinv⟩
  · simpa only [List.map_map, Function.comp_def, shiftCorner] using hside
  · unfold fanWraps
    simp only [List.length_map]
    have hcount :
        (List.range fan.length).countP (fun k =>
          !spec.upperRay (fan.map (shiftCorner i j))[k]! &&
            spec.upperRay (fan.map (shiftCorner i j))[(k + 1) % fan.length]!) =
        (List.range fan.length).countP (fun k =>
          !spec.upperRay fan[k]! && spec.upperRay fan[(k + 1) % fan.length]!) := by
      apply List.countP_congr
      intro k hk
      have hk₀ : k < fan.length := List.mem_range.mp hk
      have hn : (k + 1) % fan.length < fan.length :=
        Nat.mod_lt _ (by omega)
      simp only [getElem!_shift fan i j k hk₀, getElem!_shift fan i j _ hn,
        upperRay, outgoing, shiftCorner]
    exact hcount.trans hwrap
  · intro k hk
    have hk₀ : k < fan.length := by simpa using hk
    have hn : (k + 1) % fan.length < fan.length :=
      Nat.mod_lt _ (by omega)
    obtain ⟨hpos, hhalf, heq⟩ := hfan k hk₀
    simpa only [List.length_map, getElem!_shift fan i j k hk₀,
      getElem!_shift fan i j _ hn, cornerCross, outgoing, incoming,
      rayHalfPlaneCheck, upperRay, shiftCorner] using And.intro hpos (And.intro hhalf heq)

/-- Complete cyclic configurations at every actual vertex of every lattice
tile, not just at base-cell representatives. -/
def AllVertexConfigurations (spec : PeriodicSpec d) (expected : List Nat) : Prop :=
  ∀ i j : Int, ∀ t, t < spec.cellTiles.size →
    ∀ e, e < spec.cellTiles[t]!.vertices.size →
      spec.VertexConfiguration (spec.tileAt i j t).vertices[e]! expected

theorem allVertexFans_sound (spec : PeriodicSpec d) (hd : 0 < d)
    (axes : CoordinateAxes) (expected : List Nat)
    (hcheck : spec.allVertexFans axes expected = true) :
    spec.AllVertexConfigurations expected := by
  intro i j t ht e he
  have hbase := spec.allVertexFans_base_sound hd axes expected hcheck t ht e he
  have hglobal := spec.vertexConfiguration_translate _ expected hbase i j
  simpa [tileAt, translatePeriodicTile, getElem!_pos, he] using hglobal

/-- The same configuration in the real Euclidean plane: membership is tested
at real points, adjacent rays agree, and every turn has positive determinant. -/
def RealVertexConfiguration (spec : PeriodicSpec d) (target : ℝ × ℝ)
    (expected : List Nat) : Prop :=
  ∃ fan : List Corner,
    fan ≠ [] ∧ fan.Nodup ∧
    (∀ c, c ∈ fan ↔ c.tile < spec.cellTiles.size ∧
      c.vertex < spec.cellTiles[c.tile]!.vertices.size ∧
        (spec.cornerPoint c).toPlane = target) ∧
    (∃ k, k < expected.length ∧
      ((fan.map fun c => spec.cellTiles[c.tile]!.sides) =
        expected.drop k ++ expected.take k ∨
       (fan.map fun c => spec.cellTiles[c.tile]!.sides) =
        expected.reverse.drop k ++ expected.reverse.take k)) ∧
    spec.fanWraps fan = 1 ∧
    (∀ k, k < fan.length →
      0 < parallelogramDet (spec.outgoing fan[k]!).toPlane
          (spec.incoming fan[k]!).toPlane ∧
        (spec.upperRay fan[k]! = true ↔ 0 ≤ (spec.outgoing fan[k]!).toPlane.2) ∧
        (spec.incoming fan[k]!).toPlane =
          (spec.outgoing fan[(k + 1) % fan.length]!).toPlane)

theorem vertexConfiguration_toPlane (spec : PeriodicSpec d) (hd : 0 < d)
    (hinj : Function.Injective (QuadraticInt.toReal : QuadraticInt d → ℝ))
    (target : PointQ d) (expected : List Nat)
    (h : spec.VertexConfiguration target expected) :
    spec.RealVertexConfiguration target.toPlane expected := by
  have hpoint : Function.Injective (PointQ.toPlane : PointQ d → ℝ × ℝ) := by
    intro p q hp
    have hx : p.x = q.x := hinj (congrArg Prod.fst hp)
    have hy : p.y = q.y := hinj (congrArg Prod.snd hp)
    cases p
    cases q
    exact congrArg₂ PointQ.mk hx hy
  obtain ⟨fan, hne, hn, hm, hs, hw, hf⟩ := h
  refine ⟨fan, hne, hn, ?_, hs, hw, ?_⟩
  · intro c
    rw [hm c, hpoint.eq_iff]
  · intro k hk
    obtain ⟨hpos, hhalf, heq⟩ := hf k hk
    refine ⟨?_, ?_, congrArg PointQ.toPlane heq⟩
    · rw [← PointQ.cross_toReal hd.le]
      exact hpos
    · constructor
      · exact QuadraticInt.isNonneg_sound hd.le _
      · intro hy
        have hneg := QuadraticInt.isPos_sound hd (-(spec.outgoing fan[k]!).y)
        simp only [rayHalfPlaneCheck, Bool.or_eq_true] at hhalf
        rcases hhalf with hupper | hlower
        · exact hupper
        · have hn := hneg hlower
          change 0 < (QuadraticInt.neg (spec.outgoing fan[k]!).y).toReal at hn
          rw [QuadraticInt.toReal_neg] at hn
          change 0 ≤ (spec.outgoing fan[k]!).y.toReal at hy
          linarith

def AllRealVertexConfigurations (spec : PeriodicSpec d) (expected : List Nat) : Prop :=
  ∀ i j : Int, ∀ t, t < spec.cellTiles.size →
    ∀ e, e < spec.cellTiles[t]!.vertices.size →
      spec.RealVertexConfiguration (spec.tileAt i j t).vertices[e]!.toPlane expected

theorem allVertexConfigurations_toPlane (spec : PeriodicSpec d) (hd : 0 < d)
    (hinj : Function.Injective (QuadraticInt.toReal : QuadraticInt d → ℝ))
    (expected : List Nat) (h : spec.AllVertexConfigurations expected) :
    spec.AllRealVertexConfigurations expected := by
  intro i j t ht e he
  exact spec.vertexConfiguration_toPlane hd hinj _ expected (h i j t ht e he)

end Tessella.Exact.PeriodicSpec

namespace Tessella.Exact

theorem square_vertex_configuration :
    squareSpec.AllVertexConfigurations [4, 4, 4, 4] :=
  squareSpec.allVertexFans_sound (by decide) (0, 2) _ square_vertex_fan_check

theorem truncatedSquare_vertex_configuration :
    truncatedSquareSpec.AllVertexConfigurations [4, 8, 8] :=
  truncatedSquareSpec.allVertexFans_sound (by decide) (0, 2) _ truncatedSquare_vertex_fan_check

theorem triangular_vertex_configuration :
    triangularSpec.AllVertexConfigurations [3, 3, 3, 3, 3, 3] :=
  triangularSpec.allVertexFans_sound (by decide) (0, 3) _ triangular_vertex_fan_check

theorem hexagonal_vertex_configuration :
    hexagonalSpec.AllVertexConfigurations [6, 6, 6] :=
  hexagonalSpec.allVertexFans_sound (by decide) (0, 3) _ hexagonal_vertex_fan_check

theorem trihexagonal_vertex_configuration :
    trihexagonalSpec.AllVertexConfigurations [3, 6, 3, 6] :=
  trihexagonalSpec.allVertexFans_sound (by decide) (0, 3) _ trihexagonal_vertex_fan_check

theorem elongatedTriangular_vertex_configuration :
    elongatedTriangularSpec.AllVertexConfigurations [3, 3, 3, 4, 4] :=
  elongatedTriangularSpec.allVertexFans_sound
    (by decide) (0, 2) _ elongatedTriangular_vertex_fan_check

theorem truncatedHexagonal_vertex_configuration :
    truncatedHexagonalSpec.AllVertexConfigurations [3, 12, 12] :=
  truncatedHexagonalSpec.allVertexFans_sound
    (by decide) (0, 2) _ truncatedHexagonal_vertex_fan_check

theorem snubSquare_vertex_configuration :
    snubSquareSpec.AllVertexConfigurations [3, 3, 4, 3, 4] :=
  snubSquareSpec.allVertexFans_sound (by decide) (0, 2) _ snubSquare_vertex_fan_check

theorem snubHexagonal_vertex_configuration :
    snubHexagonalSpec.AllVertexConfigurations [3, 3, 3, 3, 6] :=
  snubHexagonalSpec.allVertexFans_sound (by decide) (0, 3) _ snubHexagonal_vertex_fan_check

theorem rhombitrihexagonal_vertex_configuration :
    rhombitrihexagonalSpec.AllVertexConfigurations [3, 4, 6, 4] :=
  rhombitrihexagonalSpec.allVertexFans_sound
    (by decide) (0, 2) _ rhombitrihexagonal_vertex_fan_check

theorem truncatedTrihexagonal_vertex_configuration :
    truncatedTrihexagonalSpec.AllVertexConfigurations [4, 6, 12] :=
  truncatedTrihexagonalSpec.allVertexFans_sound
    (by decide) (0, 3) _ truncatedTrihexagonal_vertex_fan_check

theorem square_real_vertex_configuration :
    squareSpec.AllRealVertexConfigurations [4, 4, 4, 4] :=
  squareSpec.allVertexConfigurations_toPlane (by decide)
    QuadraticInt.toReal_injective_two _ square_vertex_configuration

theorem truncatedSquare_real_vertex_configuration :
    truncatedSquareSpec.AllRealVertexConfigurations [4, 8, 8] :=
  truncatedSquareSpec.allVertexConfigurations_toPlane (by decide)
    QuadraticInt.toReal_injective_two _ truncatedSquare_vertex_configuration

theorem triangular_real_vertex_configuration :
    triangularSpec.AllRealVertexConfigurations [3, 3, 3, 3, 3, 3] :=
  triangularSpec.allVertexConfigurations_toPlane (by decide)
    QuadraticInt.toReal_injective_three _ triangular_vertex_configuration

theorem hexagonal_real_vertex_configuration :
    hexagonalSpec.AllRealVertexConfigurations [6, 6, 6] :=
  hexagonalSpec.allVertexConfigurations_toPlane (by decide)
    QuadraticInt.toReal_injective_three _ hexagonal_vertex_configuration

theorem trihexagonal_real_vertex_configuration :
    trihexagonalSpec.AllRealVertexConfigurations [3, 6, 3, 6] :=
  trihexagonalSpec.allVertexConfigurations_toPlane (by decide)
    QuadraticInt.toReal_injective_three _ trihexagonal_vertex_configuration

theorem elongatedTriangular_real_vertex_configuration :
    elongatedTriangularSpec.AllRealVertexConfigurations [3, 3, 3, 4, 4] :=
  elongatedTriangularSpec.allVertexConfigurations_toPlane (by decide)
    QuadraticInt.toReal_injective_three _ elongatedTriangular_vertex_configuration

theorem truncatedHexagonal_real_vertex_configuration :
    truncatedHexagonalSpec.AllRealVertexConfigurations [3, 12, 12] :=
  truncatedHexagonalSpec.allVertexConfigurations_toPlane (by decide)
    QuadraticInt.toReal_injective_three _ truncatedHexagonal_vertex_configuration

theorem snubSquare_real_vertex_configuration :
    snubSquareSpec.AllRealVertexConfigurations [3, 3, 4, 3, 4] :=
  snubSquareSpec.allVertexConfigurations_toPlane (by decide)
    QuadraticInt.toReal_injective_three _ snubSquare_vertex_configuration

theorem snubHexagonal_real_vertex_configuration :
    snubHexagonalSpec.AllRealVertexConfigurations [3, 3, 3, 3, 6] :=
  snubHexagonalSpec.allVertexConfigurations_toPlane (by decide)
    QuadraticInt.toReal_injective_three _ snubHexagonal_vertex_configuration

theorem rhombitrihexagonal_real_vertex_configuration :
    rhombitrihexagonalSpec.AllRealVertexConfigurations [3, 4, 6, 4] :=
  rhombitrihexagonalSpec.allVertexConfigurations_toPlane (by decide)
    QuadraticInt.toReal_injective_three _ rhombitrihexagonal_vertex_configuration

theorem truncatedTrihexagonal_real_vertex_configuration :
    truncatedTrihexagonalSpec.AllRealVertexConfigurations [4, 6, 12] :=
  truncatedTrihexagonalSpec.allVertexConfigurations_toPlane (by decide)
    QuadraticInt.toReal_injective_three _ truncatedTrihexagonal_vertex_configuration

end Tessella.Exact
