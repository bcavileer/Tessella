import Lean.Data.Json
import Tessella.Exact.NumberLine

open Lean Tessella.Exact.NumberLine

private def fraction (x : Rat) : Json :=
  Json.mkObj [("numerator", toJson x.num), ("denominator", toJson x.den)]

private def jsonRows (values : Array Json) : String :=
  "[\n" ++ String.intercalate ",\n" (values.toList.map fun row => "  " ++ row.compress) ++ "\n]\n"

private def writeRows (directory name : String) (values : Array Json) : IO Unit :=
  IO.FS.writeFile s!"{directory}/{name}.json" (jsonRows values)

def main (args : List String) : IO Unit := do
  match args with
  | [directory] =>
    let positions := restingPositions.toArray
    let commonStep := positions.map fun position =>
      Json.mkObj [
        ("numerator", toJson position.num),
        ("denominator", toJson position.den),
        ("landings", toJson ((List.range stepLimit).map fun i =>
          landing position (i + 1)))
      ]
    let midpoint := midpointEndpoints.map fun endpoint =>
      Json.mkObj [
        ("numerator", toJson endpoint.num),
        ("denominator", toJson endpoint.den),
        ("midpoints", Json.arr (midpointEndpoints.map fun other =>
          fraction (midpoint endpoint other)))
      ]
    let diagonal := #[Json.mkObj [
      ("initial", toJson (initialTriangles.map fun (a, b, c) => [a, b, c])),
      ("final", toJson (finalTriangles.map fun (a, b, c) => [a, b, c])),
      ("square", toJson diagonalSquare)
    ]]
    let nearMisses := approximations.map fun (p, q) =>
      Json.mkObj [
        ("p", toJson p),
        ("q", toJson q),
        ("square", toJson (p ^ 2)),
        ("diagonalSquare", toJson (2 * q ^ 2)),
        ("difference", toJson (areaDifference p q))
      ]
    let parity := (List.range parityCountLimit).toArray.map fun index =>
      let count := index + 1
      let (even, square, twiceSquare) := parityReading count
      Json.mkObj [
        ("count", toJson count),
        ("even", toJson even),
        ("square", toJson square),
        ("twiceSquare", toJson twiceSquare)
      ]
    IO.FS.createDirAll directory
    writeRows directory "common-step" commonStep
    writeRows directory "midpoint" midpoint
    writeRows directory "diagonal-rearrangement" diagonal
    writeRows directory "near-misses" nearMisses
    writeRows directory "parity" parity
  | _ => throw (IO.userError "Usage: emit_number_line <output-directory>")
