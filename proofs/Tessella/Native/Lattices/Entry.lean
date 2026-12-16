module

public import Tessella.Native.Lattices.E8

/-!
# Native entry points for lattice generators

Exports C entry points for higher-dimensional lattice and root-system graphs.
-/

public section

/-- Versioned exact E8 root graph; the result is not a polygon tile buffer. -/
@[export tessella_e8_graph]
def tessellaE8Graph (_ : Unit) : FloatArray :=
  Tessella.Native.E8.graphPayload
