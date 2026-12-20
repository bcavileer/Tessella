import Tessella.Exact.Gilbreath

namespace Tests.Gilbreath

open Tessella.Exact.Gilbreath

example : triangle [2, 3, 5, 7, 11, 13] 6 =
    [[2, 3, 5, 7, 11, 13], [1, 2, 2, 4, 2], [1, 0, 2, 2], [1, 2, 0], [1, 2], [1]] := by decide

/-- A near miss: the start 2, 3, 7, 8 breaks the pattern in its second row. -/
example : row [2, 3, 7, 8] 1 = [1, 4, 1] ∧ row [2, 3, 7, 8] 2 = [3, 3] := by decide

example : isWall [1, 0, 2, 2, 0] ∧ !isWall [1, 0, 3] ∧ !isWall [2, 0] := by decide

/-- The reduction to the halved gaps on the first six primes: the halved gaps of 3, 5, 7, 11, 13
are 1, 1, 2, 1, and the heads of their triangle are all at most 1, as the heads 1 of the prime
triangle require. -/
example : (triangle [1, 1, 2, 1] 4).map (·.head?) = [some 1, some 0, some 1, some 1] := by decide

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError s!"Gilbreath: {message}")

def runAll : IO Unit := do
  let small := sieve 100_000
  check (small.toList == (List.range 100_001).filter isPrimeB)
    "the sieve disagreed with trial division below 10^5."
  let start := [2, 3, 7, 8, 9, 11, 12]
  let fromSequence := (List.range 7).map fun k =>
    ((List.range 7).map (val (start.getD · 0) k)).take (7 - k)
  check (fromSequence == triangle start 7)
    "the sequence and list triangles disagreed."
  let primes := firstPrimes millionPrimes
  check (primes.size == millionPrimes && primes.back? == some 15_485_863)
    "the millionth prime is not 15,485,863."
  let gap := largestGapIndex primes
  check (gap == 325_851 && primes[gap]! == 4_652_353 && primes[gap + 1]! - primes[gap]! == 154)
    s!"the largest gap below the millionth prime is not 154 after 4,652,353 (got index {gap})."
  check (wallCertificate primes.toList wallDepth)
    "the first million primes are not a wall at depth 147."
  check (!wallCertificate primes.toList (wallDepth - 1))
    "the first million primes are already a wall at depth 146."

end Tests.Gilbreath
