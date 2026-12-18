import Tessella.Exact.NumberLine

namespace Tests.NumberLine

open Tessella.Exact.NumberLine

example : ((List.range 4).map approximation) = [(1, 1), (3, 2), (7, 5), (17, 12)] ∧
    areaDifference 3 2 = 1 ∧ areaDifference 7 5 = -1 := by decide

def runAll : IO Unit := do
  unless (landing (3 / 4) 3, landing (3 / 4) 4, landing (3 / 4) 8) ==
      ((2, false), (3, true), (6, true)) do
    throw (IO.userError "Common-step readings disagreed for thirds, quarters, or eighths.")
  unless restingPositions.contains (1 / 12) && !restingPositions.contains (1 / 13) do
    throw (IO.userError "The resting-position table did not enforce the denominator limit.")
  unless midpoint 0 (1 / 8) == 1 / 16 do
    throw (IO.userError "The midpoint was rounded onto the endpoint grid.")

end Tests.NumberLine
