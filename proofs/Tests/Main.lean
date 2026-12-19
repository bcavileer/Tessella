import Tests.PenroseWindow
import Tests.AmmannBeenkerWindow
import Tests.FloatBoundary
import Tests.NumberLine
import Tests.Gilbreath

def main : IO Unit := do
  IO.println "Running Tessella Lean test suite..."
  Tests.FloatBoundary.runAll
  Tests.NumberLine.runAll
  Tests.Gilbreath.runAll
  IO.println "All Tessella Lean tests passed."
