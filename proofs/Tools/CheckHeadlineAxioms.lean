import Lean
import Tessella.Proofs.Ledger
import Tools.FloatBoundary

open Lean Tessella.Proofs.Ledger

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

private def collectDeclAxioms (env : Environment) (decls : Array Name) : Array Name := Id.run do
  let mut pending := decls
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let some info := env.find? name | continue
    match info with
    | .axiomInfo _ => axioms := axioms.push name
    | _ =>
      for dep in info.getUsedConstantsAsSet do
        if !visited.contains dep then
          pending := pending.push dep
      if let .inductInfo ind := info then
        for ctor in ind.ctors do
          if !visited.contains ctor then
            pending := pending.push ctor
      if let .recInfo r := info then
        for rule in r.rules do
          if !visited.contains rule.ctor then
            pending := pending.push rule.ctor
          for dep in rule.rhs.getUsedConstants do
            if !visited.contains dep then
              pending := pending.push dep
  return axioms

def main : IO Unit := do
  Tools.FloatBoundary.check
  initSearchPath (← findSysroot)
  let mut seenMods : Std.HashSet Name := {}
  let mut imports : Array Import := #[]
  for entry in entries do
    if !seenMods.contains entry.module then
      seenMods := seenMods.insert entry.module
      imports := imports.push { module := entry.module }
  let env ← importModules imports {}
  let owner := fun name => env.getModuleIdxFor? name |>.bind (env.header.moduleNames[·]?)
  let unexpectedAxioms := fun decls =>
    (collectDeclAxioms env decls).filter fun ax => !allowedAxioms.contains ax
  -- Share a visited set on the success path; identify the offending theorem on failure.
  let hasUnexpected := !(unexpectedAxioms (entries.map (·.decl))).isEmpty
  let mut checked := 0
  for entry in entries do
    if (env.find? entry.decl).isNone then
      throw <| IO.userError s!"Headline theorem not found: {entry.decl} (expected in {entry.module})"
    match owner entry.decl with
    | some mod =>
      if mod != entry.module then
        throw <| IO.userError
          s!"Headline theorem {entry.decl} belongs to {mod}, not {entry.module}"
    | none =>
      throw <| IO.userError s!"Headline theorem {entry.decl} has no owning module"
    if hasUnexpected then
      let unexpected := unexpectedAxioms #[entry.decl]
      if !unexpected.isEmpty then
        throw <| IO.userError
          s!"Non-standard axioms in {entry.decl}: {unexpected.toList}"
    checked := checked + 1
  IO.println s!"Headline axiom audit passed ({checked} theorems across {imports.size} modules; standard axioms only)."
