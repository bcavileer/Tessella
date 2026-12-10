import Lean.Data.Json.Basic
import Vir.Resources
import TessellaWasm.Resources

def main (args : List String) : IO Unit := do
  let [output] := args |
    throw <| IO.userError "usage: lake exe publish_tessella_wasm OUTPUT_DIRECTORY"
  let directory := System.FilePath.mk output
  let site ← IO.ofExcept <|
    (TessellaWasm.Resources.resources.forSite "lib/vir").mapError reprStr
  for file in site.files do
    let path := directory / file.path
    IO.FS.createDirAll (path.parent.getD directory)
    IO.FS.writeBinFile path file.bytes
  let config := Lean.Json.mkObj [
    ("runtimeModule", Lean.toJson site.runtimeModule),
    ("runtimeManifest", Lean.toJson site.runtimeManifest),
    ("programManifest", Lean.toJson site.programManifests[0]!)
  ]
  IO.FS.writeFile (directory / "app.json") config.compress
  IO.println s!"Published {directory}"
