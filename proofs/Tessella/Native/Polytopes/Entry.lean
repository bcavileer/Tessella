module

public import Tessella.Native.Polytopes.Cell600

/-!
# Native entry points for polytopes

Exports C entry points for exact polytope data.
-/

public section

/-- Versioned exact 600-cell coordinates and topology. -/
@[export tessella_cell600]
def tessellaCell600 (_ : Unit) : FloatArray :=
  Tessella.Native.Cell600.dataPayload
