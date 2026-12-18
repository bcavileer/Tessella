import Lean.Data.Json
import Tessella.Exact.NumberLine

open Lean Tessella.Exact.NumberLine

private def fraction (x : Rat) : Json := toJson (x.num, x.den)

private def data : Json := Id.run do
  let positions := restingPositions.toArray
  let endpoints := (positions.filter (· ≤ 1) |>.filter (fun x => x.den ≤ 8)).push 0
  let endpoints := endpoints.toList.mergeSort (· ≤ ·) |>.toArray
  let countLimit := 16
  return Json.mkObj [
    ("commonStep", Json.mkObj [
      ("positions", .arr (positions.map fraction)),
      ("landings", toJson (positions.map fun x =>
        (List.range stepLimit).map fun i => landing x (i + 1)))
    ]),
    ("midpoint", Json.mkObj [
      ("endpoints", .arr (endpoints.map fraction)),
      ("midpoints", .arr (endpoints.map fun a => .arr (endpoints.map fun b => fraction (midpoint a b))))
    ]),
    ("diagonal", Json.mkObj [
      ("initial", toJson (initialTriangles.map fun (a, b, c) => [a, b, c])),
      ("final", toJson (finalTriangles.map fun (a, b, c) => [a, b, c])),
      ("square", toJson diagonalSquare)
    ]),
    ("approximations", toJson ((List.range 8).map fun n =>
      let (p, q) := approximation n
      [Int.ofNat p, Int.ofNat q, Int.ofNat (p^2), Int.ofNat (2*q^2), areaDifference p q])),
    ("parity", Json.mkObj [
      ("counts", toJson ((List.range countLimit).map fun i => i + 1)),
      ("readings", toJson ((List.range countLimit).map fun i =>
        let p := i + 1
        Json.mkObj [("even", toJson (p % 2 == 0)), ("square", toJson (p^2)),
          ("twiceSquare", toJson (2*p^2))]))
    ])
  ]

def main (args : List String) : IO Unit := do
  let output := data.compress ++ "\n"
  match args with
  | [path] => IO.FS.writeFile path output
  | ["--check", path] =>
    unless (← IO.FS.readFile path) == output do
      throw (IO.userError s!"Stale number-line data: regenerate {path} with emit_number_line.")
  | _ => throw (IO.userError "Usage: emit_number_line [--check] <output.json>")
