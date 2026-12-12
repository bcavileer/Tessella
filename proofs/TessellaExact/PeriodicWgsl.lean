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

end TessellaExact.PeriodicWgsl
