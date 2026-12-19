import Lean.Data.Json
import Tessella.Exact.Gilbreath

open Lean Tessella.Exact.Gilbreath

private def jsonRows (values : Array Json) : String :=
  "[\n" ++ String.intercalate ",\n" (values.toList.map fun row => "  " ++ row.compress) ++ "\n]\n"

private def writeRows (directory name : String) (values : Array Json) : IO Unit :=
  IO.FS.writeFile s!"{directory}/{name}.json" (jsonRows values)

def main (args : List String) : IO Unit := do
  match args with
  | [directory] =>
    let primes := firstPrimes millionPrimes
    unless primes.size == millionPrimes do
      throw (IO.userError "emit_gilbreath: could not generate the first million primes.")
    unless wallCertificate primes.toList wallDepth do
      throw (IO.userError s!"emit_gilbreath: row {wallDepth} over the first million primes is not a wall.")
    let small := (primes.extract 0 trianglePrimes).toList
    let triangleRows := (triangle small trianglePrimes).toArray.mapIdx fun k entries =>
      Json.mkObj [
        ("row", toJson k),
        ("entries", toJson entries),
        ("odd", toJson (entries.map (· % 2 == 1)))
      ]
    let gap := largestGapIndex primes
    let firstColumn := gap - meteorLead
    let meteorRowsJson := (window primes firstColumn meteorRows meteorWidth).toArray.mapIdx fun k entries =>
      Json.mkObj [
        ("row", toJson k),
        ("firstColumn", toJson firstColumn),
        ("gapColumn", toJson gap),
        ("entries", toJson entries)
      ]
    let depth := (depthStats primes.toList depthRows).mapIdx fun k (largest, column, wall) =>
      Json.mkObj [
        ("row", toJson (k + 1)),
        ("largestAfterHead", toJson largest),
        ("firstColumnAboveTwo", toJson column),
        ("wall", toJson wall)
      ]
    IO.FS.createDirAll directory
    writeRows directory "gilbreath-triangle" triangleRows
    writeRows directory "gilbreath-meteor" meteorRowsJson
    writeRows directory "gilbreath-depth" depth
  | _ => throw (IO.userError "Usage: emit_gilbreath <output-directory>")
