import Lean
import SubVerso.Module

open Lean SubVerso.Highlighting SubVerso.Module

structure TessellaSourceSegment where
  text : String
  className : Option String := none
  hoverId : Option Nat := none
  tacticId : Option Nat := none

instance : ToJson TessellaSourceSegment where
  toJson seg :=
    let fields : List (String × Json) := [("text", toJson seg.text)]
    let fields := match seg.className with
      | some c => fields ++ [("className", toJson c)]
      | none => fields
    let fields := match seg.hoverId with
      | some id => fields ++ [("hoverId", toJson id)]
      | none => fields
    let fields := match seg.tacticId with
      | some id => fields ++ [("tacticId", toJson id)]
      | none => fields
    Json.mkObj fields

structure TessellaSourceDeclaration where
  name : String
  startLine : Nat
  endLine : Nat
  deriving ToJson

structure TessellaSourceHover where
  kind : String
  name : Option String := none
  signature : Option String := none
  docs : Option String := none
  deriving BEq, Hashable

instance : ToJson TessellaSourceHover where
  toJson h :=
    let fields : List (String × Json) := [("kind", toJson h.kind)]
    let fields := match h.name with
      | some n => fields ++ [("name", toJson n)]
      | none => fields
    let fields := match h.signature with
      | some s => fields ++ [("signature", toJson s)]
      | none => fields
    let fields := match h.docs with
      | some d => fields ++ [("docs", toJson d)]
      | none => fields
    Json.mkObj fields

structure TessellaSourceHypothesis where
  names : Array String
  type : String
  deriving BEq, Hashable, ToJson

structure TessellaSourceGoal where
  name : Option String := none
  goalPrefix : String
  hypotheses : Array TessellaSourceHypothesis
  conclusion : String
  deriving BEq, Hashable

instance : ToJson TessellaSourceGoal where
  toJson g :=
    let fields : List (String × Json) := []
    let fields := match g.name with
      | some n => fields ++ [("name", toJson n)]
      | none => fields
    Json.mkObj (fields ++ [
      ("goalPrefix", toJson g.goalPrefix),
      ("hypotheses", toJson g.hypotheses),
      ("conclusion", toJson g.conclusion)
    ])

structure TessellaSourceTactic where
  goals : Array TessellaSourceGoal
  deriving BEq, Hashable, ToJson

structure TessellaSourceDocument where
  schemaVersion : Nat := 1
  module : String
  path : String
  segments : Array TessellaSourceSegment
  declarations : Array TessellaSourceDeclaration
  hovers : Array TessellaSourceHover := #[]
  tacticsCount : Nat := 0

instance : ToJson TessellaSourceDocument where
  toJson doc :=
    let fields : List (String × Json) := [
      ("schemaVersion", toJson doc.schemaVersion),
      ("module", toJson doc.module),
      ("path", toJson doc.path),
      ("segments", toJson doc.segments),
      ("declarations", toJson doc.declarations)
    ]
    let fields := if doc.hovers.isEmpty then fields else fields ++ [("hovers", toJson doc.hovers)]
    let fields := if doc.tacticsCount == 0 then fields else fields ++ [("tacticsCount", toJson doc.tacticsCount)]
    Json.mkObj fields

structure TessellaSourceTacticsDocument where
  schemaVersion : Nat := 1
  module : String
  tactics : Array TessellaSourceTactic
  deriving ToJson

def tokenClass : Token.Kind → String
  | .keyword .. => "keyword"
  | .delim .. => "delimiter"
  | .const .. | .anonCtor .. => "constant"
  | .var .. => "variable"
  | .wildcard .. => "wildcard"
  | .str .. => "string"
  | .num .. => "number"
  | .char .. => "string"
  | .option .. => "option"
  | .docComment | .lineComment | .blockComment | .commentDelim => "comment"
  | .sort .. | .levelVar .. | .levelConst .. | .levelOp .. => "type"
  | .moduleName .. => "module"
  | .withType .. => "typed"
  | .operator .. => "operator"
  | .bracket .. => "bracket"
  | .separator .. => "separator"
  | .unknown => "unknown"

private def nonEmptyOpt (s : String) : Option String :=
  let t := s.trimAscii.toString
  if t.isEmpty then none else some t

private def optNonEmpty : Option String → Option String
  | some s => nonEmptyOpt s
  | none => none

private def hoverOfToken : Token.Kind → Option TessellaSourceHover
  | .const name sig docs .. | .anonCtor name sig docs .. =>
    some {
      kind := "constant"
      name := some name.toString
      signature := nonEmptyOpt sig
      docs := optNonEmpty docs
    }
  | .var _ ty .. =>
    (nonEmptyOpt ty).map fun sig => { kind := "variable", signature := some sig }
  | .wildcard ty .. =>
    (nonEmptyOpt ty).map fun sig => { kind := "wildcard", signature := some sig }
  | .num ty .. =>
    (optNonEmpty ty).map fun sig => { kind := "number", signature := some sig }
  | .withType ty =>
    (nonEmptyOpt ty).map fun sig => { kind := "typed", signature := some sig }
  | .option name _ docs =>
    some { kind := "option", name := some name.toString, docs := optNonEmpty docs }
  | .moduleName name =>
    some { kind := "module", name := some name.toString }
  | .sort docs =>
    (optNonEmpty docs).map fun d => { kind := "type", docs := some d }
  | .keyword name _ docs | .delim name _ docs | .operator name _ docs
  | .bracket name _ docs | .separator name _ docs =>
    (optNonEmpty docs).map fun d => {
      kind := "syntax"
      name := name.map toString
      docs := some d
    }
  | _ => none

private partial def plainText : Highlighted → String
  | .token tok => tok.content
  | .text s | .unparsed s => s
  | .seq items => items.foldl (fun acc item => acc ++ plainText item) ""
  | .span _ content | .tactics _ _ _ content => plainText content
  | .point .. => ""

private def convertGoal (goal : Highlighted.Goal Highlighted) : TessellaSourceGoal :=
  {
    name := optNonEmpty goal.name
    goalPrefix := goal.goalPrefix
    hypotheses := goal.hypotheses.map fun hyp => {
      names := hyp.names.map (·.content)
      type := (plainText hyp.typeAndVal).trimAscii.toString
    }
    conclusion := (plainText goal.conclusion).trimAscii.toString
  }

private structure BuildState where
  segments : Array TessellaSourceSegment := #[]
  hovers : Array TessellaSourceHover := #[]
  hoverIndex : Std.HashMap TessellaSourceHover Nat := {}
  tactics : Array TessellaSourceTactic := #[]
  tacticIndex : Std.HashMap TessellaSourceTactic Nat := {}

private def internHover (state : BuildState) (hover : TessellaSourceHover) :
    Nat × BuildState :=
  match state.hoverIndex[hover]? with
  | some idx => (idx, state)
  | none =>
    let idx := state.hovers.size
    (idx, {
      state with
      hovers := state.hovers.push hover
      hoverIndex := state.hoverIndex.insert hover idx
    })

private def internTactic (state : BuildState) (tactic : TessellaSourceTactic) :
    Nat × BuildState :=
  match state.tacticIndex[tactic]? with
  | some idx => (idx, state)
  | none =>
    let idx := state.tactics.size
    (idx, {
      state with
      tactics := state.tactics.push tactic
      tacticIndex := state.tacticIndex.insert tactic idx
    })

def pushSegment (segments : Array TessellaSourceSegment) (segment : TessellaSourceSegment) :
    Array TessellaSourceSegment := Id.run do
  if segment.text.isEmpty then return segments
  if h : segments.size > 0 then
    let previous := segments[segments.size - 1]
    if previous.className == segment.className &&
        previous.hoverId == segment.hoverId &&
        previous.tacticId == segment.tacticId then
      return segments.set! (segments.size - 1)
        { previous with text := previous.text ++ segment.text }
  return segments.push segment

private partial def appendHighlighted (tacticId : Option Nat) (state : BuildState) :
    Highlighted → BuildState
  | .token token =>
    let isBlank := token.content.trimAscii.toString.isEmpty
    let (hoverId, state) :=
      if isBlank then (none, state)
      else match hoverOfToken token.kind with
        | some hover =>
          let (idx, state') := internHover state hover
          (some idx, state')
        | none => (none, state)
    { state with
      segments := pushSegment state.segments {
        text := token.content
        className := some (tokenClass token.kind)
        hoverId
        tacticId := if isBlank then none else tacticId
      }
    }
  | .text text | .unparsed text =>
    -- Plain whitespace/unparsed text is never an interactive tactic button.
    { state with segments := pushSegment state.segments { text } }
  | .seq items =>
    items.foldl (appendHighlighted tacticId) state
  | .span _ content =>
    appendHighlighted tacticId state content
  | .tactics goals _ _ content =>
    let tactic : TessellaSourceTactic := { goals := goals.map convertGoal }
    let (idx, state') := internTactic state tactic
    appendHighlighted (some idx) state' content
  | .point .. => state

def sourceDocument (module path source : String) (highlighted : SubVerso.Module.Module) :
    Except String (TessellaSourceDocument × Array TessellaSourceTactic) := do
  let mut state : BuildState := {}
  let mut declarations := #[]
  for item in highlighted.items do
    state := appendHighlighted none state item.code
    if let some (start, stop) := item.range then
      for name in item.defines do
        declarations := declarations.push {
          name := name.toString
          startLine := start.line
          endLine := max start.line stop.line
        }
    else if !item.defines.isEmpty then
      throw s!"SubVerso returned declarations without a source range in {module}"
  let rendered := state.segments.foldl (fun text segment => text ++ segment.text) ""
  if rendered != source then
    throw s!"SubVerso source mismatch for {module}: generated {rendered.length} characters, source has {source.length}"
  return (
    {
      module
      path
      segments := state.segments
      declarations := declarations.qsort (fun left right =>
        left.startLine < right.startLine ||
          (left.startLine == right.startLine && left.name < right.name))
      hovers := state.hovers
      tacticsCount := state.tactics.size
    },
    state.tactics
  )

def writeSource (outputDir module path sourceFile highlightedFile : String) : IO Unit := do
  let source ← IO.FS.readFile sourceFile
  let highlightedJson ← IO.FS.readFile highlightedFile
  let highlightedJson ← match Json.parse highlightedJson with
    | .ok value => pure value
    | .error error => throw <| IO.userError s!"Invalid SubVerso JSON for {module}: {error}"
  let highlighted ← match SubVerso.Module.Module.fromJson? highlightedJson with
    | .ok value => pure value
    | .error error => throw <| IO.userError s!"Invalid SubVerso module data for {module}: {error}"
  let (document, tactics) ← match sourceDocument module path source highlighted with
    | .ok value => pure value
    | .error error => throw <| IO.userError error
  IO.FS.createDirAll outputDir
  IO.FS.writeFile (System.FilePath.mk outputDir / s!"{module}.json")
    ((toJson document).compress ++ "\n")
  if !tactics.isEmpty then
    let sidecar : TessellaSourceTacticsDocument := { module, tactics }
    IO.FS.writeFile (System.FilePath.mk outputDir / s!"{module}.tactics.json")
      ((toJson sidecar).compress ++ "\n")

def main (args : List String) : IO UInt32 := do
  match args with
  | outputDir :: entries =>
    if entries.isEmpty || entries.length % 4 != 0 then
      IO.eprintln "Expected OUTPUT_DIR followed by MODULE, SOURCE_PATH, SOURCE_FILE, HIGHLIGHTED_JSON tuples."
      return 2
    try
      let rec writeEntries : List String → IO Unit
        | [] => pure ()
        | module :: path :: sourceFile :: highlightedFile :: rest => do
          writeSource outputDir module path sourceFile highlightedFile
          writeEntries rest
        | _ => throw <| IO.userError "Malformed source exporter arguments."
      writeEntries entries
      return 0
    catch error =>
      IO.eprintln error
      return 1
  | _ =>
    IO.eprintln "Expected OUTPUT_DIR followed by MODULE, SOURCE_PATH, SOURCE_FILE, HIGHLIGHTED_JSON tuples."
    return 2
