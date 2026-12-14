module

public import TessellaExact.E8
public import TessellaNative.FloatOf

public section

namespace TessellaExact.E8

/-- Versioned graph ABI: `[version, roots, edges, doubled coordinates,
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

end TessellaExact.E8
