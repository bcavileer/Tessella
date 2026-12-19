module

public import Std

@[expose] public section

/-!
# Gilbreath's difference triangle

Write a sequence in a row, take absolute differences of neighbours, and repeat.
For the primes, every row after the first appears to start with 1.

The definitions the proofs use are on infinite sequences {lit}`a : Nat → Nat`
({lit}`step{lit}`, {lit}`val{lit}`). The list versions ({lit}`diffRow{lit}`, {lit}`row`) are
for computing finite triangles, and {lit}`Tessella.Proofs.Gilbreath.row_eq_val`
links the two.
-/

namespace Tessella.Exact.Gilbreath

/-- Rows of the small triangle figure, over the first 200 primes. -/
def trianglePrimes : Nat := 200
def millionPrimes : Nat := 1_000_000
/-- The depth at which the triangle over the first million primes becomes a wall. -/
def wallDepth : Nat := 147
def meteorRows : Nat := 160
def meteorWidth : Nat := 320
/-- Columns shown to the left of the largest gap in the meteor window. -/
def meteorLead : Nat := 40
def depthRows : Nat := 160

def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- One difference step on an infinite sequence. -/
def step (a : Nat → Nat) : Nat → Nat := fun j => absDiff (a j) (a (j + 1))

/-- {lit}`val a i j` is the entry in row {lit}`i`, column {lit}`j` of the triangle over {lit}`a`. -/
def val (a : Nat → Nat) : Nat → Nat → Nat
  | 0 => a
  | i + 1 => step (val a i)

/-- One difference step on a finite row; the result is one entry shorter. -/
def diffRow (l : List Nat) : List Nat := List.zipWith absDiff l l.tail

def row (l : List Nat) : Nat → List Nat
  | 0 => l
  | k + 1 => diffRow (row l k)

/-- Trial division up to the square root: slow and easy to prove correct. -/
def isPrimeB (n : Nat) : Bool :=
  2 ≤ n && (List.range' 2 (n.sqrt - 1)).all (n % · != 0)

/-- The primes up to {lit}`n`, by the sieve of Eratosthenes. -/
def sieve (n : Nat) : Array Nat := Id.run do
  let mut composite := Array.replicate (n + 1) false
  let mut primes : Array Nat := #[]
  for p in [2:n + 1] do
    if !composite[p]! then
      primes := primes.push p
      for k in [p:n / p + 1] do
        composite := composite.set! (p * k) true
  return primes

/-- The first {lit}`count` primes, sieving up to a doubling bound. -/
def firstPrimes (count : Nat) : Array Nat := Id.run do
  let mut bound := 16
  for _ in [0:64] do
    let primes := sieve bound
    if count ≤ primes.size then
      return primes.extract 0 count
    bound := 2 * bound
  return #[]

/-- A row is a wall when it is 1 followed only by 0s and 2s. -/
def isWall : List Nat → Bool
  | 1 :: t => t.all fun x => x == 0 || x == 2
  | _ => false

def leadsWithOne (l : List Nat) : Bool := l.head? == some 1

/-- Rows {lit}`0, …, depth - 1` from {lit}`r` lead with 1, and row {lit}`depth` is a wall. -/
def wallCertificateFrom : List Nat → Nat → Bool
  | r, 0 => isWall r
  | r, k + 1 => leadsWithOne r && wallCertificateFrom (diffRow r) k

/-- Rows {lit}`1, …, depth` over {lit}`l` lead with 1, and row {lit}`depth` is a wall. -/
def wallCertificate (l : List Nat) (depth : Nat) : Bool :=
  depth != 0 && wallCertificateFrom (diffRow l) (depth - 1)

/-- Rows {lit}`0, …, rows - 1` over {lit}`l`. -/
def triangle (l : List Nat) (rows : Nat) : List (List Nat) :=
  (List.range rows).map (row l)

/-- Rows {lit}`0, …, rows - 1` over the primes starting at {lit}`column`, each cut to {lit}`width` entries. -/
def window (primes : Array Nat) (column rows width : Nat) : List (List Nat) :=
  let slice := (primes.extract column (column + width + rows - 1)).toList
  (triangle slice rows).map (·.take width)

/-- The index {lit}`i` of the first largest gap {lit}`primes[i+1] - primes[i]`. -/
def largestGapIndex (primes : Array Nat) : Nat := Id.run do
  let mut best := 0
  let mut bestGap := 0
  for i in [0:primes.size - 1] do
    let gap := primes[i + 1]! - primes[i]!
    if bestGap < gap then
      best := i
      bestGap := gap
  return best

/-- The largest entry after the head, and the first column holding an entry above 2. -/
def rowStats (r : List Nat) : Nat × Option Nat :=
  ((r.drop 1).foldl max 0, r.findIdx? (· > 2))

/-- {lit}`rowStats` and {lit}`isWall` for rows {lit}`1, …, rows` over {lit}`l`. -/
def depthStats (l : List Nat) (rows : Nat) : Array (Nat × Option Nat × Bool) := Id.run do
  let mut r := l
  let mut out : Array (Nat × Option Nat × Bool) := #[]
  for _ in [0:rows] do
    r := diffRow r
    let (largest, column) := rowStats r
    out := out.push (largest, column, isWall r)
  return out

end Tessella.Exact.Gilbreath
