module

import TessellaExact.PeriodicWgsl

public def main (args : List String) : IO UInt32 := do
  match args with
  | [output] =>
    if let some parent := (System.FilePath.mk output).parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile output TessellaExact.PeriodicWgsl.hexagonalWgsl
    IO.FS.writeFile ((System.FilePath.mk output).withExtension "json")
      TessellaExact.PeriodicWgsl.hexagonalMetadata.compress
    IO.println s!"wrote {output}"
    return 0
  | _ =>
    IO.eprintln "usage: emit_hex_wgsl OUTPUT.wgsl"
    return 1
