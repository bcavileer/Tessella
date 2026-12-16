import Tests.PenroseWindow
import Tests.AmmannBeenkerWindow
import Tests.FloatBoundary

def main : IO Unit := do
  IO.println "Running Tessella Lean test suite..."
  Tests.FloatBoundary.runAll
  IO.println "All Tessella Lean tests passed."
