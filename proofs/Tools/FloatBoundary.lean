import Lean

open Lean

namespace Tools.FloatBoundary

private def isFloatBoundaryName (name : Name) : Bool :=
  [`Float, `Float32, `FloatArray].any (·.isPrefixOf name)

private def fail {α : Type} (message : String) : IO α :=
  throw (IO.userError s!"Exact Float boundary failed: {message}")

def check (exactDir : System.FilePath := "Tessella/Exact")
    (exactRoot : Name := `Tessella.Exact)
    (nativeRoot : Name := `Tessella.Native) : IO Unit := do
  let exactDir ←
    if ← exactDir.pathExists then pure exactDir
    else if ← ("proofs" / exactDir).pathExists then pure ("proofs" / exactDir)
    else pure exactDir
  let modules ← (forEachModuleInDir exactDir fun suffix =>
    modify (·.push (exactRoot ++ suffix)) : StateT (Array Name) IO PUnit)
    |>.run #[]
  let modules := modules.2
  if modules.isEmpty then
    fail s!"no modules found under {exactDir}"
  initSearchPath (← findSysroot)
  let env ← importModules (modules.map fun name => { module := name }) {}
  for name in modules do
    unless env.header.modules.any (fun m => m.module == name && m.hasData) do
      fail s!"module {name} was not loaded"
  for name in env.header.moduleNames do
    if nativeRoot.isPrefixOf name || (`Mathlib).isPrefixOf name then
      fail s!"exact import graph contains forbidden module {name}"

  let owner := fun name => env.getModuleIdxFor? name |>.bind (env.header.moduleNames[·]?)
  let exactDeclarations := env.constants.toList.filterMap fun (name, _) =>
    if (owner name).any (exactRoot.isPrefixOf ·) then some name else none
  let mut pending := exactDeclarations.toArray.map fun name => (name, ([] : List Name))
  let mut visited : Std.HashSet Name := {}
  while let some (name, parents) := pending.back? do
    pending := pending.pop
    if visited.contains name then
      continue
    visited := visited.insert name
    let path := name :: parents
    let describePath := fun () => String.intercalate " -> " (path.reverse.map toString)
    let some info := env.find? name | fail s!"unresolved constant: {describePath ()}"
    let some mod := owner name | fail s!"no owning module: {describePath ()}"
    if isFloatBoundaryName name || nativeRoot.isPrefixOf mod then
      fail s!"forbidden dependency: {describePath ()} ({mod})"
    for dependency in info.getUsedConstantsAsSet do
      pending := pending.push (dependency, path)
    if let .inductInfo type := info then
      for ctor in type.ctors do
        pending := pending.push (ctor, path)
    if let .recInfo recursor := info then
      for rule in recursor.rules do
        pending := pending.push (rule.ctor, path)
        for dependency in rule.rhs.getUsedConstants do
          pending := pending.push (dependency, path)

  IO.println s!"Exact Float & Mathlib boundary passed ({modules.size} modules, \
    {exactDeclarations.length} Exact declarations, {visited.size} total dependencies checked)."

end Tools.FloatBoundary
