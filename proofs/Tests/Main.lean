import Tests.PenroseWindow
import Tests.AmmannBeenkerWindow
import Tests.FloatBoundary
import Tests.NumberLine

def main : IO Unit := do
  IO.println "Running Tessella Lean test suite..."
  Tests.FloatBoundary.runAll
  Tests.NumberLine.runAll
  IO.println "All Tessella Lean tests passed."
