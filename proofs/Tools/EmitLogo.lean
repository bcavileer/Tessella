module

import Tessella.Exact.Brand.Icosahedron
import Tessella.Native.FloatUtil

/-!
# SVG emitter for the Tessella platform mark

The model, plane constructions, face orientation, and visibility are exact and proved in
{module}`Tessella.Exact.Brand.Icosahedron`; building this executable re-checks those proofs.
Floating point is introduced only for the final orthographic projection into SVG coordinates.

By default this writes the chosen mark. {lit}`--all` writes every view × construction candidate for
design exploration.
-/

open Tessella.Exact.Icosahedron Tessella.Exact Tessella.Native

private structure RationalPoint where
  numerator : Vec3
  denominator : Nat := 1

private structure Vec3f where
  x : Float
  y : Float
  z : Float

private def Vec3f.add (a b : Vec3f) : Vec3f :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

private def Vec3f.sub (a b : Vec3f) : Vec3f :=
  ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

private def Vec3f.scale (s : Float) (a : Vec3f) : Vec3f :=
  ⟨s * a.x, s * a.y, s * a.z⟩

private def Vec3f.dot (a b : Vec3f) : Float :=
  a.x * b.x + a.y * b.y + a.z * b.z

private def Vec3f.cross (a b : Vec3f) : Vec3f :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

private def Vec3f.normalize (a : Vec3f) : Vec3f :=
  a.scale (1.0 / Float.sqrt (a.dot a))

private def phiFloat : Float := (1.0 + Float.sqrt 5.0) / 2.0

private def phiToFloat (x : Phi) : Float :=
  floatOfInt x.a + floatOfInt x.b * phiFloat

private def exactVecToFloat (p : Vec3) : Vec3f :=
  ⟨phiToFloat p.x, phiToFloat p.y, phiToFloat p.z⟩

private def cameraBasis (direction : Vec3) : Vec3f × Vec3f × Vec3f :=
  let forward := (exactVecToFloat direction).normalize
  let reference : Vec3f := ⟨0.0, 1.0, 0.0⟩
  let right := reference.cross forward |>.normalize
  let up := forward.cross right
  (right, up, forward)

private def project (view : View) (point : RationalPoint) : Float × Float :=
  let (right, up, _) := cameraBasis view.direction
  let p := (exactVecToFloat point.numerator).scale (1.0 / floatOfNat point.denominator)
  let x := p.dot right
  let y := p.dot up
  (400.0 + 180.0 * x, 400.0 - 180.0 * y)

private def screenPoint (view : View) (point : RationalPoint) : String :=
  let (x, y) := project view point
  s!"{x},{y}"

private def vertexPoint (i : Nat) : RationalPoint :=
  ⟨vertexAt i, 1⟩

private def midpointPoint (e : Nat × Nat) : RationalPoint :=
  ⟨vertexAt e.1 + vertexAt e.2, 2⟩

private def faceCenterPoint (i : Nat) : RationalPoint :=
  ⟨faceCenter (faceAt i), 3⟩

private def lineSvg (view : View) (p q : RationalPoint) (color : String)
    (width opacity : String) (dash : String := "") : String :=
  let dashAttribute := if dash == "" then "" else s!" stroke-dasharray=\"{dash}\""
  let (x1, y1) := project view p
  let (x2, y2) := project view q
  s!"<line x1=\"{x1}\" y1=\"{y1}\" x2=\"{x2}\" y2=\"{y2}\" " ++
    s!"stroke=\"{color}\" stroke-width=\"{width}\" stroke-opacity=\"{opacity}\" " ++
    s!"stroke-linecap=\"round\"{dashAttribute}/>"

private def polygonSvg (view : View) (points : List RationalPoint) (fill stroke : String)
    (fillOpacity width : String) : String :=
  let screenPoints := String.intercalate " " (points.map (screenPoint view))
  s!"<polygon points=\"{screenPoints}\" fill=\"{fill}\" fill-opacity=\"{fillOpacity}\" " ++
    s!"stroke=\"{stroke}\" stroke-width=\"{width}\" stroke-linejoin=\"round\"/>"

private structure Palette where
  edge : String := "#17254a"
  hiddenEdge : String := "#53617e"
  dotFill : String := "#f5efe2"
  accent : String := "#c85c43"
  gold : String := "#d9a441"
  pages : List String := ["#d9a441", "#7182bd", "#be654c"]
  frontWidth : String := "4"
  hiddenWidth : String := "2"
  pageWidth : String := "2.5"
  pageOpacity : String := "0.2"

private def darkPalette : Palette where
  edge := "#f2eadc"
  hiddenEdge := "#a4b4d2"
  dotFill := "#20263e"
  accent := "#ed876b"
  gold := "#efbd5a"
  pages := ["#efbd5a", "#9aaee4", "#e2886f"]
  frontWidth := "6"
  hiddenWidth := "3"
  pageWidth := "4"
  pageOpacity := "0.32"

private def edgeLine (view : View) (e : Edge) (front : Bool) (palette : Palette) : String :=
  let p := vertexPoint e.1.val
  let q := vertexPoint e.2.val
  if front then lineSvg view p q palette.edge palette.frontWidth "1"
  else lineSvg view p q palette.hiddenEdge palette.hiddenWidth "0.5" "8 8"

private def shellEdges (view : View) (front : Bool) (palette : Palette) : String :=
  String.join <| (edges.filter fun e => edgeFacesView e view.direction == front).map
    (edgeLine view · front palette)

private def vertexDots (view : View) (palette : Palette) : String :=
  String.join <| (List.range 12).map fun i =>
    let (x, y) := project view (vertexPoint i)
    let highlighted := i == frontmostVertex view.direction
    let fill := if highlighted then palette.accent else palette.dotFill
    let stroke := if highlighted then palette.gold else palette.edge
    let radius := if highlighted then "8" else "4"
    let opacity := if isPositive (Vec3.dot (vertexAt i) view.direction) then "1" else "0.4"
    let ring := if highlighted then
      s!"<circle cx=\"{x}\" cy=\"{y}\" r=\"13\" fill=\"none\" stroke=\"{palette.gold}\" " ++
        "stroke-width=\"2\"/>"
    else ""
    ring ++ s!"<circle cx=\"{x}\" cy=\"{y}\" r=\"{radius}\" fill=\"{fill}\" " ++
      s!"stroke=\"{stroke}\" stroke-width=\"2\" opacity=\"{opacity}\"/>"

private def rectanglePoints (indices : List Nat) : List RationalPoint :=
  indices.map vertexPoint

private def goldenRectangleOutlines (view : View) : String :=
  String.join <| rectangleIndices.map fun r =>
    polygonSvg view (rectanglePoints r) "none" "#bf7a3d" "0" "3"

private def goldenRectanglePages (view : View) (palette : Palette) : String :=
  String.join <| (rectangleIndices.zip palette.pages).map fun (r, color) =>
    polygonSvg view (rectanglePoints r) color palette.edge palette.pageOpacity palette.pageWidth

private def ringEdges (ring : List Nat) : List (Nat × Nat) :=
  (List.range ring.length).map fun i =>
    ((ring[i]?).getD 0, (ring[(i + 1) % ring.length]?).getD 0)

private def pentagonalCrowns (view : View) : String :=
  String.join <| pentagonalRings.flatMap fun ring =>
    (ringEdges ring).map fun (i, j) =>
      lineSvg view (vertexPoint i) (vertexPoint j) "#c85c43" "5" "0.95"

private def dualEdgeLine (view : View) (e : Nat × Nat) (front : Bool) : String :=
  let p := faceCenterPoint e.1
  let q := faceCenterPoint e.2
  if front then lineSvg view p q "#6373aa" "3" "0.95"
  else lineSvg view p q "#6373aa" "2" "0.45" "6 7"

private def dualEmblem (view : View) : String :=
  let dual := String.join <| dualEdges.map fun e =>
    let depth := Vec3.dot (dualVertexAt e.1 + dualVertexAt e.2) view.direction
    dualEdgeLine view e (isPositive depth)
  let centers := String.join <| (List.range 20).map fun i =>
    let (x, y) := project view (faceCenterPoint i)
    s!"<circle cx=\"{x}\" cy=\"{y}\" r=\"3\" fill=\"#d9a441\"/>"
  dual ++ centers

private def octahedronPoints (triad : Nat × Nat × Nat) : List RationalPoint :=
  [ ⟨oppositeAxisAt triad.1, 2⟩
  , ⟨-oppositeAxisAt triad.1, 2⟩
  , ⟨oppositeAxisAt triad.2.1, 2⟩
  , ⟨-oppositeAxisAt triad.2.1, 2⟩
  , ⟨oppositeAxisAt triad.2.2, 2⟩
  , ⟨-oppositeAxisAt triad.2.2, 2⟩ ]

private def octahedronEdgePairs : List (Nat × Nat) :=
  (List.range 6).flatMap fun i =>
    (List.range 6).filterMap fun j =>
      if i < j && i / 2 != j / 2 then some (i, j) else none

private def octahedronColors : List String :=
  ["#c85c43", "#d9a441", "#6578b6", "#4d827b", "#9d638f"]

private def octahedronLine (view : View) (triad : Nat × Nat × Nat) (color : String)
    (pair : Nat × Nat) : String :=
  let points := octahedronPoints triad
  let p := (points[pair.1]?).getD ⟨default, 2⟩
  let q := (points[pair.2]?).getD ⟨default, 2⟩
  let depth := Vec3.dot (p.numerator + q.numerator) view.direction
  if isPositive depth then lineSvg view p q color "2.5" "0.82"
  else lineSvg view p q color "1.5" "0.45" "5 6"

private def fiveOctahedra (view : View) : String :=
  String.join <| (orthogonalTriads.zip octahedronColors).flatMap fun (triad, color) =>
    octahedronEdgePairs.map (octahedronLine view triad color)

private inductive Treatment where
  | shell
  | goldenRectangles
  | pages
  | crowns
  | dual
  | fiveOctahedra
  deriving DecidableEq, Repr

private def Treatment.name : Treatment → String
  | .shell => "icosahedron"
  | .goldenRectangles => "golden-rectangles"
  | .pages => "golden-pages"
  | .crowns => "pentagonal-crowns"
  | .dual => "dodecahedral-dual"
  | .fiveOctahedra => "five-octahedra"

private def treatments : List Treatment :=
  [.shell, .goldenRectangles, .pages, .crowns, .dual, .fiveOctahedra]

private def treatmentGeometry (view : View) (treatment : Treatment) (palette : Palette) : String :=
  match treatment with
  | .shell => ""
  | .goldenRectangles => goldenRectangleOutlines view
  | .pages => goldenRectanglePages view palette
  | .crowns => pentagonalCrowns view
  | .dual => dualEmblem view
  | .fiveOctahedra => fiveOctahedra view

private def svgFor (view : View) (treatment : Treatment) (palette : Palette := {}) : String :=
  let title := s!"Tessella exact icosahedron — {view.name}, {treatment.name}"
  let metadata :=
    "<metadata>Exact golden-ratio icosahedron; 12 vertices, 30 edges, 20 faces. " ++
    "Front/back visibility is decided exactly in Lean. Final projected coordinates " ++
    "are Float approximations.</metadata>"
  "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 800 800\">" ++
    s!"<title>{title}</title>{metadata}" ++
    "<g fill=\"none\">" ++ shellEdges view false palette ++ "</g>" ++
    "<g>" ++ treatmentGeometry view treatment palette ++ "</g>" ++
    "<g fill=\"none\">" ++ shellEdges view true palette ++ "</g>" ++
    "<g>" ++ vertexDots view palette ++ "</g></svg>\n"

private def fileName (view : View) (treatment : Treatment) : String :=
  s!"{view.name}__{treatment.name}.svg"

/-- The chosen platform mark: oblique view of the three golden rectangles as pages. -/
private def markSvg : String :=
  svgFor ⟨"oblique", obliqueDirection⟩ .pages

private def writeFile (path : System.FilePath) (contents : String) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path contents

private def usage : String :=
  "usage: emit_tessella_logo OUTPUT.svg\n       emit_tessella_logo --dark OUTPUT.svg\n" ++
    "       emit_tessella_logo --all OUTPUT_DIRECTORY"

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--dark", output] =>
    if output.startsWith "-" then
      IO.eprintln usage
      return 1
    writeFile output (svgFor ⟨"oblique", obliqueDirection⟩ .pages darkPalette)
    IO.println s!"Wrote the dark Tessella mark to {output}."
    return 0
  | ["--all", output] =>
    for view in views do
      for treatment in treatments do
        writeFile (System.FilePath.mk output / fileName view treatment) (svgFor view treatment)
    IO.println s!"Wrote {views.length * treatments.length} exploration candidates to {output}."
    return 0
  | [output] =>
    if output.startsWith "-" then
      IO.eprintln usage
      return 1
    writeFile output markSvg
    IO.println s!"Wrote the Tessella mark to {output}."
    return 0
  | _ =>
    IO.eprintln usage
    return 1
