module

public import Tessella.Exact.Lattices.E8.Graph
public import Tessella.Native.FloatUtil


/-!
# Tessella.Native.Lattices.E8

* **Assurance tier:** Runtime / native boundary (Mathlib-free, allows {name}`Float`).
* **Proof boundary:** Host-facing {name}`Float` conversion, viewport guards, or C export; exact mathematical properties are proved in {lit}`Tessella.Proofs`.
-/

public section

namespace Tessella.Native.E8

open Tessella.Exact Tessella.Exact.E8 Tessella.Native

/-- Versioned graph ABI: {lit}`[version, roots, edges, doubled coordinates,
ordered edge endpoints, Coxeter orbit root IDs]`. -/
@[expose] def graphPayload : FloatArray := Id.run do
  let mut output := FloatArray.emptyWithCapacity 15393
  output := output.push (floatOfNat 1)
  output := output.push (floatOfNat roots.length)
  output := output.push (floatOfNat edges.length)
  for root in roots do
    for coordinate in root do
      output := output.push (floatOfInt coordinate)
  for edge in edges do
    output := output.push (floatOfNat edge.1)
    output := output.push (floatOfNat edge.2)
  for index in coxeterOrbitIndices do
    output := output.push (floatOfNat index)
  return output

end Tessella.Native.E8
