module

public meta import Tessella.Exact.Tilings.AmmannBeenker.Window
import Tessella.Exact.Tilings.AmmannBeenker.Window

open Tessella.Exact Tessella.Exact.AmmannBeenkerWindow

-- Integer square-root rounding must work on both sides of zero.
#guard floorDivSqrt2 (-3) == -3
#guard floorDivSqrt2 (-1) == -1
#guard floorDivSqrt2 0 == 0
#guard floorDivSqrt2 1 == 0
#guard floorDivSqrt2 3 == 2

-- Independent window enumeration for this query found these tile counts.
private def box : Query := ⟨-3, 3, -3, 3⟩

#guard (generateBox box defaultShift 20000 10000).map (fun xs => xs.size) == some 125
#guard (generateBox box ⟨0, 0, 0, 0⟩ 20000 10000).map (fun xs => xs.size) == some 119
#guard (generateBox box ⟨11801, 2204, -16597, 2602⟩ 20000 10000).map
  (fun xs => xs.size) == some 125
#guard (generateBox box defaultShift 440 10000).isNone
#guard (generateBox box defaultShift 20000 0).isNone
