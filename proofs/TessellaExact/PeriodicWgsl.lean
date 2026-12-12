module

public import TessellaExact.PeriodicGenerator
public import Lean

/-!
# Expressions for generated periodic WGSL

Integer lattice expressions are evaluated over mathematical integers here.
WGSL `i32` arithmetic is only equivalent when every intermediate stays in
range; the host must enforce a separately verified index bound.
-/

public section

namespace TessellaExact.PeriodicWgsl

inductive ShaderType where
  | i32
  | f32
  | vec2
  deriving DecidableEq, Repr

inductive Expr : ShaderType → Type where
  | i : Expr .i32
  | j : Expr .i32
  | int (value : Int) : Expr .i32
  | iadd (left right : Expr .i32) : Expr .i32
  | imul (left right : Expr .i32) : Expr .i32
  | toFloat (value : Expr .i32) : Expr .f32
  | sqrtThree : Expr .f32
  | sqrtRadicand (value : Nat) : Expr .f32
  | halfSize : Expr .f32
  | fadd (left right : Expr .f32) : Expr .f32
  | fmul (left right : Expr .f32) : Expr .f32
  | fneg (value : Expr .f32) : Expr .f32
  | vec (x y : Expr .f32) : Expr .vec2
  deriving Repr

syntax "wgsl_iadd(" term ", " term ")" : term
syntax "wgsl_imul(" term ", " term ")" : term
syntax "wgsl_fadd(" term ", " term ")" : term
syntax "wgsl_fmul(" term ", " term ")" : term
macro_rules
  | `(wgsl_iadd($a, $b)) => `(Expr.iadd $a $b)
  | `(wgsl_imul($a, $b)) => `(Expr.imul $a $b)
  | `(wgsl_fadd($a, $b)) => `(Expr.fadd $a $b)
  | `(wgsl_fmul($a, $b)) => `(Expr.fmul $a $b)

@[expose] def evalInt (i j : Int) : Expr .i32 → Int
  | .i => i
  | .j => j
  | .int value => value
  | .iadd left right => evalInt i j left + evalInt i j right
  | .imul left right => evalInt i j left * evalInt i j right

/-- One coefficient of `vertex + i * latticeU + j * latticeV`. -/
@[expose] def coefficient (vertex u v : Int) : Expr .i32 :=
  wgsl_iadd(wgsl_iadd(wgsl_imul(Expr.i, Expr.int u),
    wgsl_imul(Expr.j, Expr.int v)), Expr.int vertex)

theorem coefficient_eval (i j vertex u v : Int) :
    evalInt i j (coefficient vertex u v) = i * u + j * v + vertex := by
  simp [evalInt, coefficient]

@[expose] def fitsI32 (value : Int) : Prop :=
  -2147483648 ≤ value ∧ value ≤ 2147483647

/-- Every integer leaf and intermediate operation must fit in WGSL `i32`. -/
@[expose] def i32Safe (i j : Int) : {type : ShaderType} → Expr type → Prop
  | _, .i => fitsI32 i
  | _, .j => fitsI32 j
  | _, .int value => fitsI32 value
  | _, .iadd left right =>
    i32Safe i j left ∧ i32Safe i j right ∧ fitsI32 (evalInt i j (.iadd left right))
  | _, .imul left right =>
    i32Safe i j left ∧ i32Safe i j right ∧ fitsI32 (evalInt i j (.imul left right))
  | _, .toFloat value => i32Safe i j value
  | _, .sqrtThree => True
  | _, .sqrtRadicand _ => True
  | _, .halfSize => True
  | _, .fadd left right => i32Safe i j left ∧ i32Safe i j right
  | _, .fmul left right => i32Safe i j left ∧ i32Safe i j right
  | _, .fneg value => i32Safe i j value
  | _, .vec x y => i32Safe i j x ∧ i32Safe i j y

/-- Both coefficients of one exact quadratic coordinate. -/
@[expose] def quadratic (vertex u v : QuadraticInt 3) : Expr .f32 :=
  wgsl_fadd(
    Expr.toFloat (coefficient vertex.a u.a v.a),
    wgsl_fmul(Expr.toFloat (coefficient vertex.b u.b v.b), Expr.sqrtThree))

/-- Build an exact quadratic coordinate for an arbitrary periodic specification. -/
@[expose] def periodicQuadratic {d : Int} (vertex u v : QuadraticInt d) : Expr .f32 :=
  wgsl_fadd(
    Expr.toFloat (coefficient vertex.a u.a v.a),
    wgsl_fmul(Expr.toFloat (coefficient vertex.b u.b v.b), Expr.sqrtRadicand d.toNat))

/-- A vertex relative to the cell origin, before the generator's output frame. -/
@[expose] def periodicVertex {d : Int} (spec : PeriodicSpec d) (vertex : PointQ d) :
    Expr .vec2 :=
  .vec (periodicQuadratic vertex.x spec.latticeU.x spec.latticeV.x)
    (periodicQuadratic vertex.y spec.latticeU.y spec.latticeV.y)

/-- Derive the six polygon positions from the actual periodic specification.
The host provides camera-relative lattice indices and the cell origin separately. -/
@[expose] def hexVertex (vertex : PointQ 3) (pointy : Bool) : Expr .vec2 :=
  let x := wgsl_fmul(Expr.halfSize,
    quadratic vertex.x hexagonalSpec.latticeU.x hexagonalSpec.latticeV.x)
  let y := wgsl_fmul(Expr.halfSize,
    quadratic vertex.y hexagonalSpec.latticeU.y hexagonalSpec.latticeV.y)
  let (x, y) := PeriodicGenerator.hexOrient Expr.fneg pointy x y
  .vec x y

def hexVertices (pointy : Bool) : Array (Expr .vec2) :=
  (hexagonalSpec.cellTiles[0]'(by decide)).vertices.map (fun vertex => hexVertex vertex pointy)

def emit : {type : ShaderType} → Expr type → String
  | _, .i => "i"
  | _, .j => "j"
  | _, .int value => s!"({value}i)"
  | _, .iadd left right => s!"({emit left} + {emit right})"
  | _, .imul left right => s!"({emit left} * {emit right})"
  | _, .toFloat value => s!"f32({emit value})"
  | _, .sqrtThree => "sqrt(3.0)"
  | _, .sqrtRadicand value => s!"sqrt({value}.0)"
  | _, .halfSize => "half_size"
  | _, .fadd left right => s!"({emit left} + {emit right})"
  | _, .fmul left right => s!"({emit left} * {emit right})"
  | _, .fneg value => s!"(-{emit value})"
  | _, .vec x y => s!"vec2<f32>({emit x}, {emit y})"

def emitVertexFunction (name : String) (pointy : Bool) : String := Id.run do
  let mut result := s!"fn {name}(i: i32, j: i32, vertex: u32, half_size: f32) -> vec2<f32> \{\n  switch vertex \{\n"
  let mut index := 0
  for vertex in hexVertices pointy do
    result := result ++ s!"    case {index}u: \{ return {emit vertex}; }\n"
    index := index + 1
  return result ++ "    default: { return vec2<f32>(0.0, 0.0); }\n  }\n}\n"

/-- A reversed edge in an earlier cell or earlier tile owns the shared edge. -/
def hasEarlierEdgePartner {d : Int} (spec : PeriodicSpec d) (t e : Nat) : Bool :=
  let base := spec.cellTiles[t]!
  let a := base.vertices[e]!
  let b := base.vertices[(e + 1) % base.vertices.size]!
  ([-1, 0, 1] : List Int).any fun di =>
    ([-1, 0, 1] : List Int).any fun dj =>
      (List.range spec.cellTiles.size).any fun otherIndex =>
        (di < 0 || (di == 0 && (dj < 0 || (dj == 0 && otherIndex < t)))) &&
        let other := spec.cellTiles[otherIndex]!
        let offset := spec.cellOffset di dj
        (List.range other.vertices.size).any fun edge =>
          other.vertices[edge]! + offset == b &&
          other.vertices[(edge + 1) % other.vertices.size]! + offset == a

/-- Edges owned by this cell, using the same neighboring cells as the
periodic edge-matching check. -/
def ownedEdges {d : Int} (spec : PeriodicSpec d) : Array (Nat × Nat) := Id.run do
  let mut result := #[]
  for tile in [0:spec.cellTiles.size] do
    for edge in [0:spec.cellTiles[tile]!.vertices.size] do
      if !hasEarlierEdgePartner spec tile edge then
        result := result.push (tile, edge)
  return result

/-- Check that each base edge has exactly one reversed partner and that
exactly one of the two cell-relative edges owns it. -/
def edgeOwnershipValid {d : Int} (spec : PeriodicSpec d) : Bool :=
  (List.range spec.cellTiles.size).all fun t =>
    let tile := spec.cellTiles[t]!
    (List.range tile.vertices.size).all fun e =>
      let a := tile.vertices[e]!
      let b := tile.vertices[(e + 1) % tile.vertices.size]!
      let owns := !hasEarlierEdgePartner spec t e
      let partners := ([-1, 0, 1] : List Int).flatMap fun di =>
        ([-1, 0, 1] : List Int).flatMap fun dj =>
          (List.range spec.cellTiles.size).flatMap fun otherIndex =>
            let other := spec.cellTiles[otherIndex]!
            let offset := spec.cellOffset di dj
            (List.range other.vertices.size).filterMap fun edge =>
              if !(di == 0 && dj == 0 && otherIndex == t) &&
                  other.vertices[edge]! + offset == b &&
                  other.vertices[(edge + 1) % other.vertices.size]! + offset == a then
                some (!hasEarlierEdgePartner spec otherIndex edge)
              else none
      partners.length == 1 && partners.all (· != owns)

/-- Emit one cell's vertices directly from its exact periodic specification. -/
def emitPeriodicVertexFunction {d : Int} (name : String) (spec : PeriodicSpec d) : String :=
    Id.run do
  let mut result := s!"fn {name}(i: i32, j: i32, tile: u32, vertex: u32, level: f32) -> vec2<f32> \{\n  switch tile \{\n"
  for tile in [0:spec.cellTiles.size] do
    result := result ++ s!"    case {tile}u: \{\n      switch vertex \{\n"
    let vertices := spec.cellTiles[tile]!.vertices
    for vertex in [0:vertices.size] do
      result := result ++ s!"        case {vertex}u: \{ return {emit (periodicVertex spec vertices[vertex]!)}; }\n"
    result := result ++ "        default: { return vec2<f32>(0.0, 0.0); }\n      }\n    }\n"
  return result ++ "    default: { return vec2<f32>(0.0, 0.0); }\n  }\n}\n"

/-- Tile kinds, polygon sizes, and edge ownership for a periodic cell. -/
def periodicTopology {d : Int} (spec : PeriodicSpec d) (tiling : Nat) : String := Id.run do
  let mut result := "\nfn periodic_tile_info(tile: u32) -> vec2u {\n  switch tile {\n"
  for tile in [0:spec.cellTiles.size] do
    let cell := spec.cellTiles[tile]!
    let kind := PeriodicGenerator.tileKind tiling tile cell.sides
    result := result ++ s!"    case {tile}u: \{ return vec2u({cell.vertices.size}u, {kind}u); }\n"
  result := result ++ "    default: { return vec2u(0u); }\n  }\n}\n"
  result := result ++ "\nfn periodic_owned_edge(edge: u32) -> vec2u {\n  switch edge {\n"
  let edges := ownedEdges spec
  for edge in [0:edges.size] do
    let (tile, vertex) := edges[edge]!
    result := result ++ s!"    case {edge}u: \{ return vec2u({tile}u, {vertex}u); }\n"
  return result ++ "    default: { return vec2u(0u); }\n  }\n}\n"

/-- Geometry and edge ownership for the untransformed periodic cell. -/
def periodicWgsl {d : Int} (spec : PeriodicSpec d) (tiling : Nat) : String :=
  emitPeriodicVertexFunction "periodic_vertex" spec ++ periodicTopology spec tiling

/-- The parameterized cut-square vertices use the same expression builder
as the Float generator, evaluated on WGSL expressions. -/
def cutSquareWgsl : String := Id.run do
  let ops : PeriodicGenerator.CutSquareOps String :=
    ⟨"0.0", "2.0", "sqrt(2.0)",
      (fun a b => s!"({a} + {b})"), (fun a b => s!"({a} - {b})"),
      (fun a b => s!"({a} * {b})"), (fun a b => s!"({a} / {b})"),
      (fun a => s!"(-{a})")⟩
  let (a, _, tiles) := PeriodicGenerator.cutSquareCell ops "1.0" "level"
  let mut result := s!"fn periodic_vertex(i: i32, j: i32, tile: u32, vertex: u32, level: f32) -> vec2<f32> \{\n  let offset = vec2<f32>(f32(i), f32(j)) * {a};\n  switch tile \{\n"
  for tile in [0:tiles.size] do
    result := result ++ s!"    case {tile}u: \{\n      switch vertex \{\n"
    let vertices := tiles[tile]!.2
    for vertex in [0:vertices.size] do
      let (x, y) := vertices[vertex]!
      result := result ++ s!"        case {vertex}u: \{ return offset + vec2<f32>({x}, {y}); }\n"
    result := result ++ "        default: { return offset; }\n      }\n    }\n"
  result := result ++ "    default: { return offset; }\n  }\n}\n"
  return result ++ periodicTopology truncatedSquareSpec 3

def periodicPointJson {d : Int} (point : PointQ d) : Lean.Json :=
  Lean.toJson #[#[point.x.a, point.x.b], #[point.y.a, point.y.b]]

/-- Exact lattice and polygon data accompany the generated geometry functions. -/
def periodicMetadataFor {d : Int} (spec : PeriodicSpec d) (u v : PointQ d)
    (frames : Array Lean.Json) (shader : String) : Lean.Json :=
  let signature := shader.toUTF8.foldl
    (fun (value : UInt32) byte => (value ^^^ byte.toUInt32) * 16777619) 2166136261
  Lean.Json.mkObj [
    ("radicand", Lean.toJson d),
    ("u", periodicPointJson u),
    ("v", periodicPointJson v),
    ("tiles", Lean.Json.arr (spec.cellTiles.map fun tile =>
      Lean.Json.arr (tile.vertices.map periodicPointJson))),
    ("frameBits", Lean.Json.arr frames),
    ("edgeCount", Lean.toJson (ownedEdges spec).size),
    ("shaderHash", Lean.toJson signature.toNat)
  ]

def frameJson (frame : PeriodicGenerator.Frame) : Lean.Json :=
  Lean.toJson (#[frame.xx, frame.xy, frame.yx, frame.yy, frame.tx, frame.ty].map
    (fun value => value.toBits.toNat.repr))

def periodicMetadata {d : Int} (spec : PeriodicSpec d) (tiling : Nat) (shader : String) : Lean.Json :=
  let frames := (#[0, 1, 2] : Array Nat).filterMap fun variant => do
    let frame ← PeriodicGenerator.periodicFrame tiling variant 1.0
    return frameJson frame
  periodicMetadataFor spec spec.latticeU spec.latticeV frames shader

def cutSquareMetadata (shader : String) : Lean.Json :=
  periodicMetadataFor truncatedSquareSpec (squareSpec.latticeU.scale 2)
    (squareSpec.latticeV.scale 2)
    #[frameJson ⟨1.0, 0.0, 0.0, 1.0, 0.0, 0.0⟩] shader

def cutSquareZeroMetadata (shader : String) : Lean.Json :=
  periodicMetadataFor squareSpec squareSpec.latticeU squareSpec.latticeV
    #[frameJson ⟨2.0, 0.0, 0.0, 2.0, 0.0, 0.0⟩] shader

/-- Generated WGSL geometry functions. The caller supplies the render pipeline. -/
def hexagonalWgsl : String :=
  "// Generated from TessellaExact.hexagonalSpec and PeriodicGenerator.hexOrient.\n" ++
  emitVertexFunction "hex_flat_vertex" false ++ "\n" ++
  emitVertexFunction "hex_pointy_vertex" true

def pointJson (point : PointQ 3) (pointy : Bool) : Lean.Json :=
  let (x, y) := PeriodicGenerator.hexOrient QuadraticInt.neg pointy point.x point.y
  Lean.toJson #[#[x.a, x.b], #[y.a, y.b]]

def orientationJson (pointy : Bool) : Lean.Json :=
  Lean.Json.mkObj [
    ("u", pointJson hexagonalSpec.latticeU pointy),
    ("v", pointJson hexagonalSpec.latticeV pointy),
    ("vertices", Lean.Json.arr ((hexagonalSpec.cellTiles[0]'(by decide)).vertices.map
      (fun vertex => pointJson vertex pointy)))
  ]

def hexagonalMetadata : Lean.Json :=
  let signature := hexagonalWgsl.toUTF8.foldl
    (fun (value : UInt32) byte => (value ^^^ byte.toUInt32) * 16777619) 2166136261
  Lean.Json.mkObj [
    ("flat", orientationJson false), ("pointy", orientationJson true),
    ("shaderHash", Lean.toJson signature.toNat)
  ]

example : wgsl_iadd(Expr.i, Expr.int 1) = Expr.iadd Expr.i (Expr.int 1) := rfl
example : (hexVertices false).size = 6 := by simp [hexVertices, hexagonalSpec]
example : (hexVertices true).size = 6 := by simp [hexVertices, hexagonalSpec]
example : edgeOwnershipValid squareSpec = true := by decide
example : edgeOwnershipValid triangularSpec = true := by decide
example : edgeOwnershipValid hexagonalSpec = true := by decide
example : edgeOwnershipValid truncatedSquareSpec = true := by decide
example : edgeOwnershipValid trihexagonalSpec = true := by decide
example : edgeOwnershipValid elongatedTriangularSpec = true := by decide
example : edgeOwnershipValid snubHexagonalSpec = true := by decide
example : edgeOwnershipValid truncatedHexagonalSpec = true := by decide
example : edgeOwnershipValid snubSquareSpec = true := by decide
example : edgeOwnershipValid rhombitrihexagonalSpec = true := by decide
example : edgeOwnershipValid truncatedTrihexagonalSpec = true := by decide

end TessellaExact.PeriodicWgsl
