import Lean
import SubVerso.Module

open Lean SubVerso.Highlighting SubVerso.Module

structure TessellaSourceSegment where
  text : String
  className : Option String := none
  deriving ToJson

structure TessellaSourceDeclaration where
  name : String
  startLine : Nat
  endLine : Nat
  deriving ToJson

structure TessellaSourceDocument where
  schemaVersion : Nat := 1
  module : String
  path : String
  segments : Array TessellaSourceSegment
  declarations : Array TessellaSourceDeclaration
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

def pushSegment (segments : Array TessellaSourceSegment) (segment : TessellaSourceSegment) :
    Array TessellaSourceSegment := Id.run do
  if segment.text.isEmpty then return segments
  if h : segments.size > 0 then
    let previous := segments[segments.size - 1]
    if previous.className == segment.className then
      return segments.set! (segments.size - 1) { previous with text := previous.text ++ segment.text }
  return segments.push segment

partial def flattenHighlighted : Highlighted → Array TessellaSourceSegment
  | .token token => #[{ text := token.content, className := some (tokenClass token.kind) }]
  | .text text | .unparsed text => #[{ text }]
  | .seq items => items.foldl (fun segments item => appendSegments segments (flattenHighlighted item)) #[]
  | .span _ content | .tactics _ _ _ content => flattenHighlighted content
  | .point .. => #[]
where
  appendSegments (left right : Array TessellaSourceSegment) : Array TessellaSourceSegment :=
    right.foldl pushSegment left

def sourceDocument (module path source : String) (highlighted : SubVerso.Module.Module) :
    Except String TessellaSourceDocument := do
  let mut segments := #[]
  let mut declarations := #[]
  for item in highlighted.items do
    segments := (flattenHighlighted item.code).foldl pushSegment segments
    if let some (start, stop) := item.range then
      for name in item.defines do
        declarations := declarations.push {
          name := name.toString
          startLine := start.line
          endLine := max start.line stop.line
        }
    else if !item.defines.isEmpty then
      throw s!"SubVerso returned declarations without a source range in {module}"
  let rendered := segments.foldl (fun text segment => text ++ segment.text) ""
  if rendered != source then
    throw s!"SubVerso source mismatch for {module}: generated {rendered.length} characters, source has {source.length}"
  return {
    module
    path
    segments
    declarations := declarations.qsort (fun left right =>
      left.startLine < right.startLine ||
        (left.startLine == right.startLine && left.name < right.name))
  }

def writeSource (outputDir module path sourceFile highlightedFile : String) : IO Unit := do
  let source ← IO.FS.readFile sourceFile
  let highlightedJson ← IO.FS.readFile highlightedFile
  let highlightedJson ← match Json.parse highlightedJson with
    | .ok value => pure value
    | .error error => throw <| IO.userError s!"Invalid SubVerso JSON for {module}: {error}"
  let highlighted ← match SubVerso.Module.Module.fromJson? highlightedJson with
    | .ok value => pure value
    | .error error => throw <| IO.userError s!"Invalid SubVerso module data for {module}: {error}"
  let document ← match sourceDocument module path source highlighted with
    | .ok value => pure value
    | .error error => throw <| IO.userError error
  IO.FS.createDirAll outputDir
  IO.FS.writeFile (System.FilePath.mk outputDir / s!"{module}.json")
    ((toJson document).compress ++ "\n")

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
