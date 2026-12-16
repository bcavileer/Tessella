import Tessella.Native.Tilings.Periodic.Generator
import Tessella.Native.Tilings.Penrose.P2
import Tessella.Native.Tilings.Penrose.P3
import Tessella.Native.Entry

/-!
# Native generator benchmark

Times the exact generators as ordinary compiled Lean, with no interpreter and
no JavaScript. Floats arrive as decimal {name}`UInt64` bit patterns so the exact
inputs match the WebAssembly benchmark in {lit}`scripts/bench-generators.mjs`.

    bench_native p2 ITER SCALE ROTSTEPS DEPTH MINX MINY MAXX MAXY
    bench_native periodic ITER ID VARIANT PARAM MINX MINY MAXX MAXY TILESIZE MAXCELLS

Each run prints one JSON line with the median time of every phase in ms.
-/

open Tessella.Exact Tessella.Native

def parseBits (s : String) : Float :=
  match s.toNat? with
  | some n => Float.ofBits n.toUInt64
  | none => 0.0 / 0.0

def medianMs (samples : Array Nat) : Float :=
  let sorted := samples.qsort (· < ·)
  Float.ofNat sorted[sorted.size / 2]! / 1000000.0

/-- Sum of the coordinates of {lit}`[kind, vertexCount, x0, y0, ...]` records; lets
{lit}`scripts/smoke-native-bridge.mjs` compare another implementation's output. -/
def coordinateChecksum (values : Array Float) : Float := Id.run do
  let mut sum := 0.0
  let mut offset := 0
  while offset < values.size do
    let count := values[offset + 1]!.toUInt64.toNat
    for i in [0:2 * count] do
      sum := sum + values[offset + 2 + i]!
    offset := offset + 2 + 2 * count
  return sum

@[noinline] def subdivide (steps depth : Nat) (box : FloatBox) : List Tessella.Exact.P2.ExactHalf :=
  Tessella.Native.P2.generateHalvesPrunedRotated steps 1 depth box

@[noinline] def merge (halves : List Tessella.Exact.P2.ExactHalf) : Array Tessella.Exact.P2.Tile :=
  Tessella.Exact.P2.mergeHalves halves

@[noinline] def toFloats (tiles : Array Tessella.Exact.P2.Tile) (scale : Float) :
    Array Float :=
  Tessella.Native.P2.tilesToFloats tiles scale 0.0

@[noinline] def subdivideP3 (steps depth : Nat) (box : FloatBox) : List Tessella.Exact.P3.ExactHalf :=
  Tessella.Native.P3.generateHalvesPrunedRotated steps 1 depth box

@[noinline] def mergeP3 (halves : List Tessella.Exact.P3.ExactHalf) : Array Tessella.Exact.P3.Tile :=
  Tessella.Exact.P3.mergeHalves halves

@[noinline] def toFloatsP3 (tiles : Array Tessella.Exact.P3.Tile) (scale : Float) :
    Array Float :=
  Tessella.Native.P3.tilesToFloats tiles scale

@[noinline] def periodic (tiling variant : Nat) (param minX minY maxX maxY tileSize : Float)
    (maxCells : Nat) : FloatArray :=
  match Tessella.Native.PeriodicGenerator.generate tiling variant param minX minY maxX maxY tileSize maxCells with
  | some values => values
  | none => FloatArray.empty

def periodicTileCount (values : FloatArray) : Nat := Id.run do
  let mut count := 0
  let mut offset := 0
  while offset < values.size do
    let vertices := values[offset + 1]!.toUInt64.toNat
    offset := offset + 2 + 2 * vertices
    count := count + 1
  return count

def periodicChecksum (values : FloatArray) : Float := Id.run do
  let mut sum := 0.0
  let mut offset := 0
  while offset < values.size do
    let count := values[offset + 1]!.toUInt64.toNat
    for i in [0:2 * count] do
      sum := sum + values[offset + 2 + i]!
    offset := offset + 2 + 2 * count
  return sum

def warmups : Nat := 3

def runP2 (iterations : Nat) (scale : Float) (steps depth : Nat)
    (box : FloatBox) : IO Unit := do
  let mut subdivideTimes : Array Nat := #[]
  let mut mergeTimes : Array Nat := #[]
  let mut floatTimes : Array Nat := #[]
  let mut totalTimes : Array Nat := #[]
  let mut halfCount := 0
  let mut tileCount := 0
  let mut floatCount := 0
  let mut checksum := 0.0
  for i in [0:iterations + warmups] do
    -- A runtime-dependent no-op keeps the compiler from sharing results
    -- between iterations.
    let jitter := Float.ofNat i * 0.0
    let box' : FloatBox := { box with minX := box.minX + jitter }
    let t0 ← IO.monoNanosNow
    let halves := subdivide steps depth box'
    halfCount := halves.length
    let t1 ← IO.monoNanosNow
    let tiles := merge halves
    tileCount := tiles.size
    let t2 ← IO.monoNanosNow
    let floats := toFloats tiles scale
    floatCount := floats.size
    let t3 ← IO.monoNanosNow
    checksum := coordinateChecksum floats
    if i ≥ warmups then
      subdivideTimes := subdivideTimes.push (t1 - t0)
      mergeTimes := mergeTimes.push (t2 - t1)
      floatTimes := floatTimes.push (t3 - t2)
      totalTimes := totalTimes.push (t3 - t0)
  IO.println
    (s!"\{\"kind\":\"p2\",\"halves\":{halfCount},\"tiles\":{tileCount}," ++
     s!"\"floats\":{floatCount},\"checksum\":{checksum},\"iterations\":{iterations}," ++
     s!"\"totalMs\":{medianMs totalTimes}," ++
     s!"\"subdivideMs\":{medianMs subdivideTimes}," ++
     s!"\"mergeMs\":{medianMs mergeTimes}," ++
     s!"\"floatsMs\":{medianMs floatTimes}}")

def runP3 (iterations : Nat) (scale : Float) (steps depth : Nat)
    (box : FloatBox) : IO Unit := do
  let mut subdivideTimes : Array Nat := #[]
  let mut mergeTimes : Array Nat := #[]
  let mut floatTimes : Array Nat := #[]
  let mut totalTimes : Array Nat := #[]
  let mut halfCount := 0
  let mut tileCount := 0
  let mut floatCount := 0
  let mut checksum := 0.0
  for i in [0:iterations + warmups] do
    let jitter := Float.ofNat i * 0.0
    let box' : FloatBox := { box with minX := box.minX + jitter }
    let t0 ← IO.monoNanosNow
    let halves := subdivideP3 steps depth box'
    halfCount := halves.length
    let t1 ← IO.monoNanosNow
    let tiles := mergeP3 halves
    tileCount := tiles.size
    let t2 ← IO.monoNanosNow
    let floats := toFloatsP3 tiles scale
    floatCount := floats.size
    let t3 ← IO.monoNanosNow
    checksum := coordinateChecksum floats
    if i ≥ warmups then
      subdivideTimes := subdivideTimes.push (t1 - t0)
      mergeTimes := mergeTimes.push (t2 - t1)
      floatTimes := floatTimes.push (t3 - t2)
      totalTimes := totalTimes.push (t3 - t0)
  IO.println
    (s!"\{\"kind\":\"p3\",\"halves\":{halfCount},\"tiles\":{tileCount}," ++
     s!"\"floats\":{floatCount},\"checksum\":{checksum},\"iterations\":{iterations}," ++
     s!"\"totalMs\":{medianMs totalTimes}," ++
     s!"\"subdivideMs\":{medianMs subdivideTimes}," ++
     s!"\"mergeMs\":{medianMs mergeTimes}," ++
     s!"\"floatsMs\":{medianMs floatTimes}}")

def runPeriodic (iterations tiling variant : Nat) (param minX minY maxX maxY tileSize : Float)
    (maxCells : Nat) : IO Unit := do
  let mut times : Array Nat := #[]
  let mut tileCount := 0
  let mut floatCount := 0
  let mut checksum := 0.0
  for i in [0:iterations + warmups] do
    let jitter := Float.ofNat i * 0.0
    let t0 ← IO.monoNanosNow
    let floats := periodic tiling variant param (minX + jitter) minY maxX maxY tileSize maxCells
    tileCount := periodicTileCount floats
    floatCount := floats.size
    let t1 ← IO.monoNanosNow
    checksum := periodicChecksum floats
    if i ≥ warmups then times := times.push (t1 - t0)
  IO.println
    (s!"\{\"kind\":\"periodic\",\"tiles\":{tileCount},\"floats\":{floatCount}," ++
     s!"\"checksum\":{checksum}," ++
     s!"\"iterations\":{iterations},\"totalMs\":{medianMs times}}")

def runAmmann (iterations : Nat) (window : Bool) (minX minY maxX maxY tileSize : Float) :
    IO Unit := do
  let mut times : Array Nat := #[]
  let mut tileCount := 0
  for i in [0:iterations + warmups] do
    let jitter := Float.ofNat i * 0.0
    let t0 ← IO.monoNanosNow
    let result := if window then
      tessellaAmmannBeenkerWindow (minX + jitter) minY maxX maxY tileSize
        (Int32.ofInt 1801) (Int32.ofInt 2204) (Int32.ofInt 3403) (Int32.ofInt 2602)
    else tessellaAmmannBeenker (minX + jitter) minY maxX maxY tileSize
    let some floats := result | throw (IO.userError "Ammann-Beenker benchmark request refused")
    tileCount := periodicTileCount floats
    let t1 ← IO.monoNanosNow
    if i ≥ warmups then times := times.push (t1 - t0)
  IO.println (s!"\{\"kind\":\"ammann\",\"tiles\":{tileCount}," ++
    s!"\"iterations\":{iterations},\"totalMs\":{medianMs times}}")

def main (args : List String) : IO UInt32 := do
  match args with
  | ["p2", iterations, scale, steps, depth, minX, minY, maxX, maxY] =>
    match iterations.toNat?, steps.toNat?, depth.toNat? with
    | some n, some k, some d =>
      runP2 n (parseBits scale) k d
        ⟨parseBits minX, parseBits minY, parseBits maxX, parseBits maxY⟩
      return 0
    | _, _, _ =>
      IO.eprintln "iterations, rotation steps and depth must be natural numbers"
      return 1
  | ["p3", iterations, scale, steps, depth, minX, minY, maxX, maxY] =>
    match iterations.toNat?, steps.toNat?, depth.toNat? with
    | some n, some k, some d =>
      runP3 n (parseBits scale) k d
        ⟨parseBits minX, parseBits minY, parseBits maxX, parseBits maxY⟩
      return 0
    | _, _, _ =>
      IO.eprintln "iterations, rotation steps and depth must be natural numbers"
      return 1
  | ["periodic", iterations, tiling, variant, param, minX, minY, maxX, maxY, tileSize, maxCells] =>
    match iterations.toNat?, tiling.toNat?, variant.toNat?, maxCells.toNat? with
    | some n, some id, some v, some limit =>
      runPeriodic n id v (parseBits param) (parseBits minX) (parseBits minY)
        (parseBits maxX) (parseBits maxY) (parseBits tileSize) limit
      return 0
    | _, _, _, _ =>
      IO.eprintln "iterations, tiling ID, variant and maxCells must be natural numbers"
      return 1
  | ["ammann", construction, iterations, minX, minY, maxX, maxY, tileSize] =>
    match iterations.toNat? with
    | some n =>
      if construction != "window" && construction != "multigrid" then
        IO.eprintln "construction must be window or multigrid"
        return 1
      runAmmann n (construction == "window") (parseBits minX) (parseBits minY)
        (parseBits maxX) (parseBits maxY) (parseBits tileSize)
      return 0
    | none =>
      IO.eprintln "iterations must be a natural number"
      return 1
  | _ =>
    IO.eprintln "usage: bench_native p2 ITER SCALE ROTSTEPS DEPTH MINX MINY MAXX MAXY"
    IO.eprintln "       bench_native periodic ITER ID VARIANT PARAM MINX MINY MAXX MAXY TILESIZE MAXCELLS"
    IO.eprintln "       bench_native ammann window|multigrid ITER MINX MINY MAXX MAXY TILESIZE"
    return 2
