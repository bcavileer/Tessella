module

public import Tessella.Exact.Tilings.Periodic.Wgsl
public import Tessella.Native.Tilings.Periodic.Generator


/-!
# Tessella.Native.Tilings.Periodic.WgslMetadata

* **Assurance tier:** Runtime / native boundary (Mathlib-free, allows {name}`Float`).
* **Proof boundary:** Host-facing {name}`Float` conversion, viewport guards, or C export; exact mathematical properties are proved in {lit}`Tessella.Proofs`.
-/

public section

namespace Tessella.Native.PeriodicWgsl

open Tessella.Exact Tessella.Exact.PeriodicWgsl Tessella.Native

def frameJson (frame : PeriodicGenerator.Frame) : Lean.Json :=
  Lean.toJson (#[frame.xx, frame.xy, frame.yx, frame.yy, frame.tx, frame.ty].map
    (fun value => value.toBits.toNat.repr))

def periodicMetadata {d : Int} (spec : PeriodicSpec d) (tiling : Nat) (shader : String) : Lean.Json :=
  let frames := (#[0, 1, 2] : Array Nat).filterMap fun variant => do
    let frame ← PeriodicGenerator.periodicFrame tiling variant 1.0
    return frameJson frame
  periodicMetadataFor spec spec.latticeU spec.latticeV frames shader

def cutSquareMetadata (shader : String) : Lean.Json :=
  periodicMetadataFor truncatedSquareSpec (squareSpec.latticeU.scale 2)
    (squareSpec.latticeV.scale 2)
    #[frameJson ⟨1.0, 0.0, 0.0, 1.0, 0.0, 0.0⟩] shader

def cutSquareZeroMetadata (shader : String) : Lean.Json :=
  periodicMetadataFor squareSpec squareSpec.latticeU squareSpec.latticeV
    #[frameJson ⟨2.0, 0.0, 0.0, 2.0, 0.0, 0.0⟩] shader

end Tessella.Native.PeriodicWgsl
