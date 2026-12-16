module

import Tessella.Exact.Tilings.Periodic.Wgsl
import Tessella.Native.Tilings.Periodic.WgslMetadata

open Tessella.Exact Tessella.Exact.PeriodicWgsl Tessella.Native.PeriodicWgsl

private def writeShader (directory : System.FilePath) (name shader : String)
    (metadata : Lean.Json) : IO Unit := do
  IO.FS.writeFile (directory / s!"periodic-{name}.wgsl") shader
  IO.FS.writeFile (directory / s!"periodic-{name}.json") metadata.compress

private def writeSpec {d : Int} (directory : System.FilePath) (name : String)
    (spec : PeriodicSpec d) (tiling : Nat) : IO Unit := do
  let shader := periodicWgsl spec tiling
  writeShader directory name shader (periodicMetadata spec tiling shader)

public def main (args : List String) : IO UInt32 := do
  match args with
  | [output] =>
    if let some parent := (System.FilePath.mk output).parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile output Tessella.Exact.PeriodicWgsl.hexagonalWgsl
    IO.FS.writeFile ((System.FilePath.mk output).withExtension "json")
      Tessella.Exact.PeriodicWgsl.hexagonalMetadata.compress
    let directory := ((System.FilePath.mk output).parent).getD "."
    writeSpec directory "square" squareSpec 0
    writeSpec directory "triangular" triangularSpec 1
    writeSpec directory "hexagonal" hexagonalSpec 2
    writeShader directory "truncated-square" cutSquareWgsl (cutSquareMetadata cutSquareWgsl)
    let zeroShader := periodicWgsl squareSpec 0
    writeShader directory "truncated-square-zero" zeroShader (cutSquareZeroMetadata zeroShader)
    writeSpec directory "trihexagonal" trihexagonalSpec 4
    writeSpec directory "elongated-triangular" elongatedTriangularSpec 5
    writeSpec directory "snub-hexagonal" snubHexagonalSpec 6
    writeSpec directory "truncated-hexagonal" truncatedHexagonalSpec 7
    writeSpec directory "snub-square" snubSquareSpec 8
    writeSpec directory "rhombitrihexagonal" rhombitrihexagonalSpec 9
    writeSpec directory "truncated-trihexagonal" truncatedTrihexagonalSpec 10
    IO.println s!"wrote {output}"
    return 0
  | _ =>
    IO.eprintln "usage: emit_periodic_wgsl OUTPUT.wgsl"
    return 1
