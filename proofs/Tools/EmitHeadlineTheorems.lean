import Lean.Data.Json
import Tessella.Proofs.Ledger

open Lean Tessella.Proofs.Ledger

def main : IO Unit := do
  if entries.isEmpty then
    throw <| IO.userError "The headline theorem ledger is empty"
  let theorems ← entries.mapM fun entry => do
    let .str _ name := entry.decl
      | throw <| IO.userError s!"Invalid headline theorem name: {entry.decl}"
    let assurance := match entry.tier with
      | .exactModel => "exactModel"
      | .runtimeCorrespondence => "runtimeCorrespondence"
    return Json.mkObj [
      ("name", toJson name),
      ("module", toJson entry.module.toString),
      ("assurance", toJson assurance)
    ]
  IO.println (Json.arr theorems).compress
