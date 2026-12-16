module

public meta import Tessella.Exact.Tilings.Penrose.Window
import Tessella.Exact.Tilings.Penrose.Window

open Tessella.Exact Tessella.Exact.PenroseWindow

private def box : Query := ⟨⟨-1, -1, -1, -1, -1⟩, ⟨1, 1, 1, 1, 1⟩⟩

-- Independent enumeration used cross products of the five hidden 3D generators.
#guard (generateBox box ⟨0, 0, 0, 0, 0⟩ 243 1000).map (fun xs => xs.size) == some 41
#guard (generateBox box ⟨100, 200, 300, 400, -1000⟩ 243 1000).map
  (fun xs => xs.size) == some 41
#guard (generateBox box ⟨1801, 2204, 3403, 2602, -10010⟩ 243 1000).map
  (fun xs => xs.size) == some 34
#guard (generateBox box ⟨1801, 2204, 3403, 2602, 0⟩ 243 1000).map
  (fun xs => xs.size) == some 56
#guard (generateBox box ⟨0, 0, 0, 0, 0⟩ 242 1000).isNone
#guard (generateBox box ⟨0, 0, 0, 0, 0⟩ 243 40).isNone
#guard (generateBox box ⟨0, 0, 0, 0, 0⟩ 243 41).isSome
#guard (generateBox ⟨⟨0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0⟩⟩
  ⟨0, 0, 0, 0, 0⟩ 1000 1000).isNone
