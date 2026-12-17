module

public import Tessella.Exact.Polytopes.Cell600
public import Tessella.Native.FloatUtil

/-!
# Tessella.Native.Cell600

* **Assurance tier:** Runtime / native boundary (Mathlib-free).
* **Proof boundary:** The payload preserves exact integer coefficients and
  simplex indices from the verified model. Conversion to JavaScript numbers
  and rendered geometry is handled by the host.
-/

public section

namespace Tessella.Native.Cell600

open Tessella.Exact.Cell600 Tessella.Exact.Icosian Tessella.Native

/-- Counts written to the versioned payload header, derived from the exact lists. -/
@[expose] def payloadCounts : Nat × Nat × Nat × Nat :=
  (vertices.length, edges.length, faces.length, cells.length)

theorem payloadCounts_eq :
    payloadCounts = (120, 720, 1200, 600) := by
  simp [payloadCounts, vertices_count, edges_count, faces_count, cells_count]

/-- Integer coefficients of the doubled exact vertex coordinates. -/
@[expose] def vertexCoefficients : List Int :=
  vertices.flatMap fun vertex =>
    [vertex.c0.a, vertex.c0.b, vertex.c1.a, vertex.c1.b,
      vertex.c2.a, vertex.c2.b, vertex.c3.a, vertex.c3.b]

@[expose] def edgeIndices : List Nat :=
  edges.flatMap fun edge => [edge.1, edge.2]

@[expose] def faceIndices : List Nat :=
  faces.flatMap fun face => [face.1, face.2.1, face.2.2]

@[expose] def cellIndices : List Nat :=
  cells.flatMap fun cell => [cell.1, cell.2.1, cell.2.2.1, cell.2.2.2]

/-- Serialize the exact source lists into the versioned FloatArray ABI. -/
@[expose] def serializePayload
    (counts : Nat × Nat × Nat × Nat)
    (coefficients : List Int) (edgeEndpoints triangleVertices tetrahedronVertices : List Nat)
    : FloatArray := Id.run do
  let mut output := FloatArray.emptyWithCapacity
    (5 + coefficients.length + edgeEndpoints.length + triangleVertices.length +
      tetrahedronVertices.length)
  output := output.push (floatOfNat 1)
  output := output.push (floatOfNat counts.1)
  output := output.push (floatOfNat counts.2.1)
  output := output.push (floatOfNat counts.2.2.1)
  output := output.push (floatOfNat counts.2.2.2)
  for coefficient in coefficients do
    output := output.push (floatOfInt coefficient)
  for index in edgeEndpoints do
    output := output.push (floatOfNat index)
  for index in triangleVertices do
    output := output.push (floatOfNat index)
  for index in tetrahedronVertices do
    output := output.push (floatOfNat index)
  return output

/-- Versioned exact-data ABI:
{lit}`[version, V, E, F, C, vertex coefficients, edge indices, face indices, cell indices]`.
Each vertex stores four doubled {lit}`ZPhi` coordinates as {lit}`(a, b)` pairs.
-/
@[expose] def dataPayload : FloatArray :=
  serializePayload payloadCounts vertexCoefficients edgeIndices faceIndices cellIndices

/-- The native payload is the ABI serialization of the verified complex lists. -/
theorem dataPayload_eq_model :
    dataPayload =
      serializePayload
        (vertices.length, edges.length, faces.length, cells.length)
        (vertices.flatMap fun vertex =>
          [vertex.c0.a, vertex.c0.b, vertex.c1.a, vertex.c1.b,
            vertex.c2.a, vertex.c2.b, vertex.c3.a, vertex.c3.b])
        (edges.flatMap fun edge => [edge.1, edge.2])
        (faces.flatMap fun face => [face.1, face.2.1, face.2.2])
        (cells.flatMap fun cell => [cell.1, cell.2.1, cell.2.2.1, cell.2.2.2]) := by
  rfl

end Tessella.Native.Cell600
