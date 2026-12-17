module

import Tessella.Exact.Brand.Marks.FordCircles
import Tessella.Exact.Brand.Marks.Rosette
import Tessella.Exact.Brand.Marks.ProofTree
import Tessella.Exact.Brand.Marks.SqrtTwo
import Tessella.Exact.Brand.Marks.SnubSquare
import Tessella.Exact.Brand.Marks.PenroseStar
import Tessella.Exact.Brand.Marks.E8Rings
import Tessella.Exact.Brand.Marks.CommutativeSquare
import Tools.BrandSvg

/-!
# SVG emitter for the series and book marks

Each mark draws an exact model from {lit}`Tessella.Exact.Brand.Marks`, where its claims are
kernel-checked; building this executable re-checks them. Floating point enters only in the
final map to the 100 × 100 canvas.
-/

open Tessella.Exact Tessella.Native Tools.BrandSvg

namespace Tools.EmitMarks

private def pi : Float := 3.141592653589793

private def ratToFloat (r : Rat) : Float := floatOfInt r.num / floatOfNat r.den

private def sqrt2 : Float := Float.sqrt 2

private def sqrt3 : Float := Float.sqrt 3

private def q2ToFloat (x : QuadraticInt 2) : Float := floatOfInt x.a + floatOfInt x.b * sqrt2

/-- Doubled {lit}`ℤ[√3]` coordinates, left doubled. -/
private def q3ToFloat (x : QuadraticInt 3) : Float := floatOfInt x.a + floatOfInt x.b * sqrt3

private def zeta8ToFloat (z : Zeta8) : Point :=
  let c := sqrt2 / 2
  (floatOfInt z.c0 + c * floatOfInt z.c1 - c * floatOfInt z.c3,
    c * floatOfInt z.c1 + floatOfInt z.c2 + c * floatOfInt z.c3)

private def zeta10ToFloat (z : Zeta10) : Point :=
  let coefficients := [z.c0, z.c1, z.c2, z.c3]
  let angle := fun (k : Nat) => pi * floatOfNat k / 5
  (List.range 4).foldl (fun (x, y) k =>
    let c := floatOfInt (coefficients.getD k 0)
    (x + c * Float.cos (angle k), y + c * Float.sin (angle k))) (0, 0)

/-- Scale model points about the origin so the farthest lands {lean}`reach` from the centre of
the canvas, with the model's {lit}`y` axis pointing up. -/
private def fit (reach : Float) (points : List Point) : Point → Point :=
  let radius := points.foldl (fun r (x, y) => max r (Float.sqrt (x * x + y * y))) 0
  let s := reach / radius
  fun (x, y) => (50 + s * x, 50 - s * y)

/-! ## Number Theory: Ford circles -/

private def fordCircles (p : Palette) : String :=
  -- Frame the middle two thirds of the unit interval, so the order-one circles become arches meeting
  -- at the top of the frame.
  let scale := 126.0
  let origin := 1.0 / 6.0
  let baseline := 81.0
  let fills := ["none", p.gold, p.accent, p.blue, p.gold]
  let circles := Marks.FordCircles.fractions.map fun (num, den) =>
    let c := Marks.FordCircles.circleOf (num, den)
    let centre := (8 + scale * (ratToFloat c.x - origin), baseline - scale * ratToFloat c.y)
    let r := scale * ratToFloat c.radius
    circle centre r (fills.getD (den - 1) p.gold) p.ink p.thin p.fill
  let clip := "<clipPath id=\"ford\"><rect x=\"8\" y=\"18\" width=\"84\" height=\"63\"/></clipPath>"
  document "Ford circles"
    ("The Ford circles of the Farey sequence of order five. Circles touch exactly at Farey " ++
      "neighbours, checked in Lean with exact rational arithmetic.")
    (s!"<g clip-path=\"url(#ford)\">{String.join circles}</g>" ++
      line (8, baseline) (92, baseline) p.ink p.stroke)
    clip

/-! ## Geometry: the eightfold rosette -/

private def rosette (p : Palette) : String :=
  let all := Marks.Rosette.tiles.flatMap id |>.map zeta8ToFloat
  let place := fit 44 all
  let draw := fun (color : String) (tile : List Zeta8) =>
    polygon (tile.map (place ∘ zeta8ToFloat)) color p.fill p.ink p.thin
  document "Eightfold rosette"
    ("Eight 45° rhombs around a point, with a square in each notch: the first ring of an " ++
      "Ammann–Beenker star. Unit edges, disjoint interiors and eightfold dihedral symmetry " ++
      "are checked in Lean over the exact cyclotomic integers.")
    (String.join (Marks.Rosette.rhombs.map (draw p.gold)) ++
      String.join (Marks.Rosette.squares.map (draw p.blue)))

/-! ## Foundations: the natural-deduction tree -/

open Marks.ProofTree in
private def proofTree (p : Palette) : String :=
  let x := fun (v : Rat) => 50 + 34 * (ratToFloat v - 1)
  let y := fun (h : Nat) => 84 - 22 * floatOfNat h
  let d := diagram
  let bars := d.bars.map fun b =>
    line (x b.left + 4, y b.height - 11) (x b.right - 4, y b.height - 11) p.ink p.stroke
  let stems := d.stems.flatMap fun ((cx, ch), (px, ph)) =>
    [line (x cx, y ch - 5) (x cx, y ch - 11) p.muted p.thin,
      line (x px, y ph + 5) (x px, y ch - 11) p.muted p.thin]
  let nodes := d.nodes.map fun n =>
    let centre := (x n.x, y n.height)
    match n.role with
    | .assumption => circle centre 3.4 p.paper p.ink p.thin
    | .step => circle centre 3.4 p.ink
    | .conclusion => circle centre 4.6 p.accent
  document "Natural-deduction tree"
    ("The derivation of A ∧ B → B ∧ A from a discharged assumption, by and-elimination, " ++
      "and-introduction and implication-introduction. Lean checks the derivation with a " ++
      "checker proved sound for truth tables, and lays out this drawing from it.")
    (String.join stems ++ String.join bars ++ String.join nodes)

/-! ## Numbers on the Line: the compass arc of √2 -/

open Marks.SqrtTwo in
private def sqrtTwo (p : Palette) : String :=
  let baseline := 70.0
  let unit := 36.0
  let place := fun (v : PointQ 2) => (12 + unit * q2ToFloat v.x, baseline - unit * q2ToFloat v.y)
  let c := place corner
  let l := place landing
  let radius := unit * sqrt2
  let ticks := ticks.map fun t =>
    let tx := 12 + unit * floatOfInt t
    line (tx, baseline - 6) (tx, baseline + 6) p.ink p.thin
  document "The compass construction of √2"
    ("A unit square on the number line; a compass centred at zero carries its diagonal down " ++
      "to √2, between one and two. The points are exact in ℤ[√2], and Lean proves that no " ++
      "fraction squares to two.")
    (polygon (square.map place) p.blue p.fill p.ink p.thin ++
      line (place origin) c p.ink p.thin ++
      s!"<path d=\"M {fmt c.1} {fmt c.2} A {fmt radius} {fmt radius} 0 0 1 {fmt l.1} {fmt l.2}\" " ++
        s!"fill=\"none\" stroke=\"{p.accent}\" stroke-width=\"{fmt p.stroke}\" " ++
        "stroke-linecap=\"round\"/>" ++
      line (8, baseline) (92, baseline) p.ink p.stroke ++ String.join ticks ++
      circle l 3.6 p.accent p.paper p.thin)

/-! ## Periodic Tilings: the snub square patch -/

open Marks.SnubSquare in
private def snubSquare (p : Palette) : String :=
  let toModel := fun (v : PointQ 3) => (q3ToFloat v.x - 1, q3ToFloat v.y - 1)
  let place := fit 44 (tiles.flatMap id |>.map toModel)
  let central := fun (t : Marks.Polygon 3) => t.all fun v => (within (q3 2 0) v)
  let draw := fun (t : Marks.Polygon 3) =>
    let color := if t.length == 3 then p.gold else if central t then p.accent else p.blue
    polygon (t.map (place ∘ toModel)) color p.fill p.ink p.thin
  document "Snub square patch"
    ("Thirteen tiles of the snub square tiling 3.3.4.3.4 around one square, cut from its " ++
      "exact lattice description over ℤ[√3]. Lean checks that the tiles do not overlap, that " ++
      "three triangles and two squares close up at each inner vertex, and the quarter-turn " ++
      "symmetry.")
    (String.join (tiles.map draw))

/-! ## Aperiodic Order: the Penrose sun -/

open Marks.PenroseStar in
private def penroseStar (p : Palette) : String :=
  let upright := fun (z : Zeta10) => let (x, y) := zeta10ToFloat z; (-y, x)
  let place := fit 44 (polygons.flatMap id |>.map upright)
  let draw := fun (color : String) (t : P3.Tile) =>
    polygon (t.vertices.toList.map (place ∘ upright)) color p.fill p.ink p.thin
  document "Penrose sun"
    ("Five thick rhombs around a point with five thin rhombs in the notches, read from the " ++
      "exact Robinson subdivision of the Penrose P3 tiling. Lean checks equal rhombs, " ++
      "disjoint interiors and fivefold dihedral symmetry.")
    (String.join (sun.map (draw p.gold)) ++ String.join (notchTiles.map (draw p.blue)))

/-! ## E8 & Exceptional Symmetry: the Coxeter rings -/

private def coxeterFrame : List Float × List Float :=
  let orbit := E8.coxeterOrbit
  let sum := fun (f : Float → Float) =>
    (List.range 8).map fun k =>
      (List.range 30).foldl (fun total s =>
        let root := orbit.getD s []
        total + f (2 * pi * floatOfNat s / 30) * floatOfInt (root.getD k 0)) 0
  let normalise := fun (axis : List Float) =>
    let norm := Float.sqrt (axis.foldl (fun t v => t + v * v) 0)
    axis.map (· / norm)
  (normalise (sum Float.cos), normalise (sum Float.sin))

private def projectRoot (root : E8.Root) : Point :=
  let (ax, ay) := coxeterFrame
  let dot := fun (axis : List Float) =>
    (axis.zip root).foldl (fun t (a, r) => t + a * floatOfInt r) 0
  (dot ax, dot ay)

private def e8Rings (p : Palette) : String :=
  let rings := Marks.E8Rings.rings.map (·.map projectRoot)
  let radius := fun (ring : List Point) =>
    match ring.head? with
    | some (x, y) => Float.sqrt (x * x + y * y)
    | none => 0
  let place := fit 44 (rings.flatten)
  let sorted := (rings.toArray.qsort fun a b => radius a < radius b).toList
  let colours := [p.accent, p.gold, p.blue, p.ink]
  let dots := (sorted.zipIdx).flatMap fun (ring, i) =>
    ring.map fun v => circle (place v) 1.35 (colours.getD (i % 4) p.ink)
  let hull := match sorted.getLast? with
    | some outer => polygon (outer.map place) "none" 0 p.ink p.thin
    | none => ""
  document "Coxeter rings of E8"
    ("The 240 roots of E8 projected to the Coxeter plane. Lean checks that the Coxeter " ++
      "element splits them into eight orbits of thirty, the eight rings; the outer ring is " ++
      "joined as a thirty-gon.")
    (hull ++ String.join dots)

/-! ## Proof & Verification: the commutative square -/

open Marks.CommutativeSquare in
private def commutativeSquare (p : Palette) : String :=
  let cornerAt := fun (i : Nat) =>
    let (x, y) := corners.getD i (0, 0)
    (floatOfInt x, floatOfInt y)
  let arrow := fun (color : String) ((s, t) : Nat × Nat) =>
    let (ax, ay) := cornerAt s
    let (bx, by_) := cornerAt t
    let length := Float.sqrt ((bx - ax) ^ 2 + (by_ - ay) ^ 2)
    let (ux, uy) := ((bx - ax) / length, (by_ - ay) / length)
    let start := (ax + 9 * ux, ay + 9 * uy)
    let tip := (bx - 9 * ux, by_ - 9 * uy)
    let wing := fun (side : Float) =>
      (tip.1 - 6 * ux + side * 4.5 * uy, tip.2 - 6 * uy - side * 4.5 * ux)
    line start tip color p.stroke ++ polyline [wing 1, tip, wing (-1)] color p.stroke
  let colourOf := fun (i : Nat) => if i < 2 then p.accent else p.blue
  let arrowsSvg := arrows.zipIdx.map fun (a, i) => arrow (colourOf i) a
  let equals :=
    line (44, 47) (56, 47) p.muted p.thin ++ line (44, 53) (56, 53) p.muted p.thin
  let dots := (List.range 4).map fun i => circle (cornerAt i) 4.2 p.ink
  document "Commutative square"
    ("Across then down equals down then across: adding one then doubling is the same map " ++
      "on the integers as doubling then adding two. Lean proves the two composites equal.")
    (String.join arrowsSvg ++ equals ++ String.join dots)

/-! ## Output -/

private def marks : List (String × (Palette → String)) :=
  [ ("series-number-theory", fordCircles)
  , ("series-geometry", rosette)
  , ("series-foundations", proofTree)
  , ("book-numbers-on-the-line", sqrtTwo)
  , ("book-periodic", snubSquare)
  , ("book-aperiodic", penroseStar)
  , ("book-e8", e8Rings)
  , ("book-proof-and-verification", commutativeSquare) ]

private def writeFile (path : System.FilePath) (contents : String) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path contents

end Tools.EmitMarks

open Tools.EmitMarks in
public def main (args : List String) : IO UInt32 := do
  match args with
  | [output] =>
    if output.startsWith "-" then
      IO.eprintln "usage: emit_tessella_marks OUTPUT_DIRECTORY"
      return 1
    for (name, draw) in marks do
      writeFile (System.FilePath.mk output / s!"{name}.svg") (draw light)
      writeFile (System.FilePath.mk output / s!"{name}-dark.svg") (draw dark)
    IO.println s!"Wrote {2 * marks.length} marks to {output}."
    return 0
  | _ =>
    IO.eprintln "usage: emit_tessella_marks OUTPUT_DIRECTORY"
    return 1
