import Lean
import Tools.FloatBoundary

/-!
# Negative fixture tests for the Exact Float & Mathlib boundary checker

Builds temporary single-file Lake packages that deliberately violate the
Exact boundary (explicit Float/Float32/FloatArray, inferred Float, private
Float in an unimported nested module, multi-hop private Float, foreign struct
with Float field, direct Native import, missing {lit}`.olean`, unbuildable orphan)
and asserts that {lit}`check_float_boundary` rejects each one with the expected reason.
-/

namespace Tests.FloatBoundary

private def runCmd (cwd : System.FilePath) (cmd : String) (args : Array String) :
    IO IO.Process.Output :=
  IO.Process.output { cmd, args, cwd := some cwd }

private def assertCheckFails (cwd : System.FilePath) (checkerBin : System.FilePath)
    (label : String) (expected : List String) : IO Unit := do
  let build ← runCmd cwd "lake" #["build", "Tessella.Exact"]
  let (code, combined) ←
    if build.exitCode != 0 then
      pure (build.exitCode, build.stdout ++ build.stderr)
    else do
      let res ← runCmd cwd "lake" #["env", checkerBin.toString]
      pure (res.exitCode, res.stdout ++ res.stderr)
  if code == 0 then
    throw <| IO.userError s!"Expected failure for {label}, but passed:\n{combined}"
  for needle in expected do
    if (combined.splitOn needle).length < 2 then
      throw <| IO.userError s!"Unexpected failure for {label} (missing '{needle}'):\n{combined}"
  IO.println s!"  PASS rejected {label}"

def runAll : IO Unit := do
  let proofRoot : System.FilePath ←
    if ← (System.FilePath.mk "lean-toolchain").pathExists then pure "."
    else pure "proofs"
  let buildChecker ← runCmd proofRoot "lake" #["build", "check_float_boundary"]
  if buildChecker.exitCode != 0 then
    throw <| IO.userError
      s!"Failed to build check_float_boundary:\n{buildChecker.stdout}\n{buildChecker.stderr}"
  let checkerBin ← IO.FS.realPath (proofRoot / ".lake/build/bin/check_float_boundary")
  let toolchain ← IO.FS.readFile (proofRoot / "lean-toolchain")
  let mktemp ← IO.Process.output { cmd := "mktemp", args := #["-d"] }
  if mktemp.exitCode != 0 then
    throw <| IO.userError s!"mktemp failed: {mktemp.stderr}"
  let fixture := System.FilePath.mk mktemp.stdout.trimAscii.toString
  try
    IO.FS.writeFile (fixture / "lean-toolchain") toolchain
    IO.FS.createDirAll (fixture / "Tessella" / "Exact" / "Nested")
    IO.FS.writeFile (fixture / "lakefile.toml") (
      "name = \"boundaryFixture\"\n\n" ++
      "[[lean_lib]]\nname = \"Tessella.Exact\"\nroots = [\"Tessella.Exact\"]\nglobs = [\"Tessella.Exact.+\"]\n\n" ++
      "[[lean_lib]]\nname = \"Tessella.Native\"\nroots = [\"Tessella.Native\"]\nglobs = [\"Tessella.Native.+\"]\n\n" ++
      "[[lean_lib]]\nname = \"Helpers\"\n"
    )
    let rootMod := fixture / "Tessella" / "Exact" / "Root.lean"
    let orphanMod := fixture / "Tessella" / "Exact" / "Nested" / "Orphan.lean"
    IO.FS.writeFile rootMod "def root : Nat := 1\n"
    IO.FS.writeFile orphanMod "private def orphan : Nat := 2\n"
    let okBuild ← runCmd fixture "lake" #["build", "Tessella.Exact"]
    if okBuild.exitCode != 0 then
      throw <| IO.userError s!"Clean fixture build failed:\n{okBuild.stdout}\n{okBuild.stderr}"
    let okCheck ← runCmd fixture "lake" #["env", checkerBin.toString]
    if okCheck.exitCode != 0 then
      throw <| IO.userError s!"Clean fixture check failed:\n{okCheck.stdout}\n{okCheck.stderr}"
    IO.println "  PASS clean exact fixture accepted"

    -- Unbuilt module check
    let notBuilt := fixture / "Tessella" / "Exact" / "Nested" / "NotBuilt.lean"
    IO.FS.writeFile notBuilt "def notBuilt : Nat := 3\n"
    let nbCheck ← runCmd fixture "lake" #["env", checkerBin.toString]
    if nbCheck.exitCode == 0 || ((nbCheck.stdout ++ nbCheck.stderr).splitOn "NotBuilt.olean").length < 2 then
      throw <| IO.userError s!"Expected missing .olean failure, got:\n{nbCheck.stdout}\n{nbCheck.stderr}"
    IO.FS.removeFile notBuilt
    IO.println "  PASS rejected missing .olean"

    -- Explicit Float / Float32 / FloatArray
    for ty in ["Float", "Float32", "FloatArray"] do
      IO.FS.writeFile rootMod s!"def explicit : Option {ty} := none\n"
      assertCheckFails fixture checkerBin s!"explicit {ty}" [s!"explicit -> {ty} ("]

    -- Inferred Float
    IO.FS.writeFile rootMod "def inferred := 0.5\n"
    assertCheckFails fixture checkerBin "inferred Float" ["inferred ->", "-> Float"]

    -- Private Float in unimported nested module
    IO.FS.writeFile rootMod "def root : Nat := 1\n"
    IO.FS.writeFile orphanMod "module\nprivate def orphan : Float := 0.0\n"
    assertCheckFails fixture checkerBin "private Float in orphan" ["orphan ->", "-> Float"]
    IO.FS.writeFile orphanMod "private def orphan : Nat := 2\n"

    -- Multi-hop private Float in helper module
    IO.FS.writeFile (fixture / "Helpers.lean") (
      "module\nprivate def leaf (n : Nat) : Nat := (Float.ofNat n).toUInt64.toNat\n" ++
      "private def middle (n : Nat) : Nat := leaf n\n" ++
      "public def outer (n : Nat) : Nat := middle n\n"
    )
    IO.FS.writeFile rootMod "import Helpers\ndef fromOtherModule (n : Nat) := outer n\n"
    assertCheckFails fixture checkerBin "multi-hop private Float"
      ["fromOtherModule -> outer", "middle ->", "leaf ->", "-> Float"]

    -- Foreign struct with Float field
    IO.FS.writeFile (fixture / "Helpers.lean") "structure Box where\n  width : Float\n"
    IO.FS.writeFile rootMod "import Helpers\ndef ignoresBox (_ : Box) : Nat := 0\n"
    assertCheckFails fixture checkerBin "foreign struct with Float field"
      ["ignoresBox -> Box -> Box.mk", "-> Float"]
    IO.FS.removeFile (fixture / "Helpers.lean")

    -- Direct import of Tessella.Native
    IO.FS.createDirAll (fixture / "Tessella" / "Native")
    IO.FS.writeFile (fixture / "Tessella" / "Native" / "Entry.lean") "def nativeRoot : Nat := 0\n"
    IO.FS.writeFile rootMod "import Tessella.Native.Entry\ndef root : Nat := 1\n"
    assertCheckFails fixture checkerBin "direct import of Tessella.Native"
      ["exact import graph contains forbidden module Tessella.Native"]

    -- Unbuildable orphan module
    IO.FS.writeFile rootMod "def root : Nat := 1\n"
    IO.FS.writeFile orphanMod "def broken : Nat := \"not a natural number\"\n"
    assertCheckFails fixture checkerBin "unbuildable orphan" ["Orphan.lean:"]
  finally
    let _ ← IO.Process.output { cmd := "rm", args := #["-rf", fixture.toString] }

end Tests.FloatBoundary
