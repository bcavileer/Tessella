import TessellaExact.Rhombitrihexagonal
import TessellaExact.P2
import TessellaExact.P3

/-!
# Native generator benchmark

Times the exact generators as ordinary compiled Lean, with no interpreter and
no JavaScript. Floats arrive as decimal `UInt64` bit patterns so the exact
inputs match the TypeScript benchmark in `scripts/bench-generators.mjs`.

    bench_native p2 ITER SCALE ROTSTEPS DEPTH MINX MINY MAXX MAXY
    bench_native rhombi ITER MINX MINY MAXX MAXY TILESIZE

Each run prints one JSON line with the median time of every phase in ms.
-/

open TessellaExact

def parseBits (s : String) : Float :=
  match s.toNat? with
  | some n => Float.ofBits n.toUInt64
  | none => 0.0 / 0.0

def medianMs (samples : Array Nat) : Float :=
  let sorted := samples.qsort (· < ·)
  Float.ofNat sorted[sorted.size / 2]! / 1000000.0

/-- Sum of the coordinates of `[kind, vertexCount, x0, y0, ...]` records; lets
`scripts/smoke-native-bridge.mjs` compare another implementation's output. -/
def coordinateChecksum (values : Array Float) : Float := Id.run do
  let mut sum := 0.0
  let mut offset := 0
  while offset < values.size do
    let count := values[offset + 1]!.toUInt64.toNat
    for i in [0:2 * count] do
      sum := sum + values[offset + 2 + i]!
    offset := offset + 2 + 2 * count
  return sum

@[noinline] def subdivide (steps depth : Nat) (box : P2.FloatBox) : List P2.ExactHalf :=
  P2.generateHalvesPrunedRotated steps 1 depth box

@[noinline] def merge (halves : List P2.ExactHalf) : Array P2.Tile :=
  P2.mergeHalves halves

@[noinline] def toFloats (tiles : Array P2.Tile) (scale : Float) :
    Array Float :=
  P2.tilesToFloats tiles scale 0.0

@[noinline] def subdivideP3 (steps depth : Nat) (box : P2.FloatBox) : List P3.ExactHalf :=
  P3.generateHalvesPrunedRotated steps 1 depth box

@[noinline] def mergeP3 (halves : List P3.ExactHalf) : Array P3.Tile :=
  P3.mergeHalves halves

@[noinline] def toFloatsP3 (tiles : Array P3.Tile) (scale : Float) :
    Array Float :=
  P3.tilesToFloats tiles scale

@[noinline] def rhombi (minX minY maxX maxY tileSize : Float) : Array Float :=
  generateBoundsFloat minX minY maxX maxY tileSize

def warmups : Nat := 3

def runP2 (iterations : Nat) (scale : Float) (steps depth : Nat)
    (box : P2.FloatBox) : IO Unit := do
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
    let box' : P2.FloatBox := { box with minX := box.minX + jitter }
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
    (box : P2.FloatBox) : IO Unit := do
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
    let box' : P2.FloatBox := { box with minX := box.minX + jitter }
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

def runRhombi (iterations : Nat) (minX minY maxX maxY tileSize : Float) :
    IO Unit := do
  let mut times : Array Nat := #[]
  let mut floatCount := 0
  let mut checksum := 0.0
  for i in [0:iterations + warmups] do
    let jitter := Float.ofNat i * 0.0
    let t0 ← IO.monoNanosNow
    let floats := rhombi (minX + jitter) minY maxX maxY tileSize
    floatCount := floats.size
    let t1 ← IO.monoNanosNow
    checksum := coordinateChecksum floats
    if i ≥ warmups then times := times.push (t1 - t0)
  let tileCount := (generateBounds minX minY maxX maxY tileSize).size
  IO.println
    (s!"\{\"kind\":\"rhombi\",\"tiles\":{tileCount},\"floats\":{floatCount}," ++
     s!"\"checksum\":{checksum}," ++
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
  | ["rhombi", iterations, minX, minY, maxX, maxY, tileSize] =>
    match iterations.toNat? with
    | some n =>
      runRhombi n (parseBits minX) (parseBits minY) (parseBits maxX)
        (parseBits maxY) (parseBits tileSize)
      return 0
    | none =>
      IO.eprintln "iterations must be a natural number"
      return 1
  | _ =>
    IO.eprintln "usage: bench_native p2 ITER SCALE ROTSTEPS DEPTH MINX MINY MAXX MAXY"
    IO.eprintln "       bench_native rhombi ITER MINX MINY MAXX MAXY TILESIZE"
    return 2
