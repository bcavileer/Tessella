module

public import Tessella.Exact.Tilings.Periodic.VertexConfig

/-!
# Exact affine symmetry certificates

Matrices and offsets share an integer denominator. Matching compares
numerators, so integer division cannot silently certify a rounded image.
-/

public section

namespace Tessella.Exact.PeriodicSpec

variable {d : Int}

structure LinearMotion (d : Int) where
  xx : QuadraticInt d
  xy : QuadraticInt d
  yx : QuadraticInt d
  yy : QuadraticInt d
  denominator : Int
  deriving DecidableEq, Repr

structure ExactIsometry (d : Int) extends LinearMotion d where
  offset : PointQ d
  deriving DecidableEq, Repr

@[expose] def LinearMotion.numerator (f : LinearMotion d) (p : PointQ d) : PointQ d :=
  ⟨f.xx * p.x + f.xy * p.y, f.yx * p.x + f.yy * p.y⟩

@[expose] def LinearMotion.orthogonalCheck (f : LinearMotion d) : Bool :=
  f.denominator != 0 &&
    f.xx * f.xx + f.yx * f.yx == QuadraticInt.ofInt (f.denominator * f.denominator) &&
    f.xy * f.xy + f.yy * f.yy == QuadraticInt.ofInt (f.denominator * f.denominator) &&
    f.xx * f.xy + f.yx * f.yy == QuadraticInt.zero

@[expose] def ExactIsometry.numerator (f : ExactIsometry d) (p : PointQ d) : PointQ d :=
  f.toLinearMotion.numerator p + f.offset

@[expose] def dividePoint (p : PointQ d) (n : Int) : PointQ d :=
  ⟨⟨p.x.a / n, p.x.b / n⟩, ⟨p.y.a / n, p.y.b / n⟩⟩

structure TileImage where
  i : Int
  j : Int
  tile : Nat
  start : Nat
  reverse : Bool
  deriving DecidableEq, Repr, Inhabited

@[expose] def TileImage.vertexIndex (image : TileImage) (n k : Nat) : Nat :=
  if image.reverse then (image.start + n - k % n) % n else (image.start + k) % n

@[expose] def tileImageCheck (spec : PeriodicSpec d) (f : ExactIsometry d)
    (t : Nat) (image : TileImage) : Bool :=
  let source := spec.cellTiles[t]!
  let target := spec.cellTiles[image.tile]!
  image.tile < spec.cellTiles.size &&
    image.start < target.vertices.size &&
    source.sides == target.sides &&
    source.vertices.size == target.vertices.size &&
    decide (((List.range source.vertices.size).map
      (image.vertexIndex target.vertices.size)).Perm (List.range target.vertices.size)) &&
    (List.range source.vertices.size).all fun k =>
      f.numerator source.vertices[k]! ==
        (target.vertices[image.vertexIndex target.vertices.size k]! +
          spec.cellOffset image.i image.j).scale f.denominator

@[expose] def tileImages (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (f : ExactIsometry d) (t : Nat) : List TileImage :=
  let first := dividePoint (f.numerator spec.cellTiles[t]!.vertices[0]!) f.denominator
  (List.range spec.cellTiles.size).flatMap fun t' =>
    (List.range spec.cellTiles[t']!.vertices.size).flatMap fun e' =>
      let ij := spec.candidateCell axes first spec.cellTiles[t']!.vertices[e']!
      [TileImage.mk ij.1 ij.2 t' e' false, TileImage.mk ij.1 ij.2 t' e' true]

@[expose] def findTileImage (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (f : ExactIsometry d) (t : Nat) : Option TileImage :=
  (spec.tileImages axes f t).find? (spec.tileImageCheck f t)

@[expose] def latticeImages (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (f : LinearMotion d) : (Int × Int) × (Int × Int) :=
  (spec.candidateCell axes (dividePoint (f.numerator spec.latticeU) f.denominator)
      PointQ.zero,
    spec.candidateCell axes (dividePoint (f.numerator spec.latticeV) f.denominator)
      PointQ.zero)

@[expose] def latticeMotionCheck (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (f : LinearMotion d) : Bool :=
  let uv := spec.latticeImages axes f
  let det := uv.1.1 * uv.2.2 - uv.2.1 * uv.1.2
  spec.coordinateDet axes != 0 &&
    f.orthogonalCheck &&
    f.numerator spec.latticeU ==
      (spec.cellOffset uv.1.1 uv.1.2).scale f.denominator &&
    f.numerator spec.latticeV ==
      (spec.cellOffset uv.2.1 uv.2.2).scale f.denominator &&
    (det == 1 || det == -1)

@[expose] def symmetryCheck (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (f : ExactIsometry d) : Bool :=
  let images := (List.range spec.cellTiles.size).filterMap (spec.findTileImage axes f)
  spec.latticeMotionCheck axes f.toLinearMotion &&
    decide ((images.map (·.tile)).Perm (List.range spec.cellTiles.size))

/-- Anchor the image of the first base vertex at a specified exact vertex. -/
@[expose] def anchoredMotion (spec : PeriodicSpec d) (f : LinearMotion d)
    (target : PointQ d) : ExactIsometry d :=
  { f with
    offset := target.scale f.denominator - f.numerator spec.cellTiles[0]!.vertices[0]! }

@[expose] def hasAnchoredSymmetry (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (f : LinearMotion d) : Bool :=
  (List.range spec.cellTiles.size).any fun t =>
    (List.range spec.cellTiles[t]!.vertices.size).any fun e =>
      spec.symmetryCheck axes (spec.anchoredMotion f spec.cellTiles[t]!.vertices[e]!)

@[expose] def vertexTransitivityCheck (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (motions : List (LinearMotion d)) : Bool :=
  0 < spec.cellTiles.size && 0 < spec.cellTiles[0]!.vertices.size &&
    (List.range spec.cellTiles.size).all fun t =>
      (List.range spec.cellTiles[t]!.vertices.size).all fun e =>
        motions.any fun f =>
          spec.symmetryCheck axes (spec.anchoredMotion f spec.cellTiles[t]!.vertices[e]!)

@[expose] def linearSymmetryCount (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (motions : List (LinearMotion d)) : Nat :=
  motions.countP (spec.hasAnchoredSymmetry axes)

@[expose] def rotationMotion (a s : QuadraticInt d) : LinearMotion d :=
  ⟨a, -s, s, a, 2⟩

@[expose] def reflectionMotion (a s : QuadraticInt d) : LinearMotion d :=
  ⟨a, s, s, -a, 2⟩

@[expose] def LinearMotion.identity : LinearMotion d :=
  ⟨QuadraticInt.one, QuadraticInt.zero, QuadraticInt.zero, QuadraticInt.one, 1⟩

@[expose] def LinearMotion.comp (f g : LinearMotion d) : LinearMotion d :=
  ⟨f.xx * g.xx + f.xy * g.yx, f.xx * g.xy + f.xy * g.yy,
    f.yx * g.xx + f.yy * g.yx, f.yx * g.xy + f.yy * g.yy,
    f.denominator * g.denominator⟩

@[expose] def LinearMotion.sameMap (f g : LinearMotion d) : Bool :=
  f.denominator != 0 && g.denominator != 0 &&
    f.xx.scale g.denominator == g.xx.scale f.denominator &&
    f.xy.scale g.denominator == g.xy.scale f.denominator &&
    f.yx.scale g.denominator == g.yx.scale f.denominator &&
    f.yy.scale g.denominator == g.yy.scale f.denominator

@[expose] def ExactIsometry.comp (f g : ExactIsometry d) : ExactIsometry d :=
  { f.toLinearMotion.comp g.toLinearMotion with
    offset := f.toLinearMotion.numerator g.offset + f.offset.scale g.denominator }

@[expose] def compositionCell (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (f h : ExactIsometry d) : Int × Int :=
  spec.candidateCell axes
    (dividePoint (f.offset.scale h.denominator - h.offset.scale f.denominator)
      (f.denominator * h.denominator)) ⟨QuadraticInt.zero, QuadraticInt.zero⟩

@[expose] def compositionRelationCheck (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (f g h : ExactIsometry d) : Bool :=
  let product := f.comp g
  let ij := spec.compositionCell axes product h
  product.toLinearMotion.sameMap h.toLinearMotion &&
    product.offset.scale h.denominator ==
      h.offset.scale product.denominator +
        (spec.cellOffset ij.1 ij.2).scale (product.denominator * h.denominator)

structure MotionCertificate (d : Int) where
  motion : ExactIsometry d
  images : Array TileImage
  deriving Repr

@[expose] def compositionRelationsCheck (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (certificates : List (MotionCertificate d)) : Bool :=
  certificates.all fun f =>
    certificates.all fun g =>
      certificates.any fun h => spec.compositionRelationCheck axes f.motion g.motion h.motion

@[expose] def motionCertificateCheck (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (certificate : MotionCertificate d) : Bool :=
  spec.latticeMotionCheck axes certificate.motion.toLinearMotion &&
    certificate.images.size == spec.cellTiles.size &&
    (List.range spec.cellTiles.size).all (fun t =>
      spec.tileImageCheck certificate.motion t certificate.images[t]!) &&
    decide ((certificate.images.toList.map (·.tile)).Perm (List.range spec.cellTiles.size))

@[expose] def generateMotionCertificate (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (f : LinearMotion d) : Option (MotionCertificate d) := do
  let candidates := (List.range spec.cellTiles.size).flatMap fun t =>
    (List.range spec.cellTiles[t]!.vertices.size).map fun e =>
      spec.anchoredMotion f spec.cellTiles[t]!.vertices[e]!
  let motion ← candidates.find? (spec.symmetryCheck axes)
  let images := (List.range spec.cellTiles.size).filterMap (spec.findTileImage axes motion)
  return ⟨motion, images.toArray⟩

@[expose] def vertexOrbitCheck (spec : PeriodicSpec d) (axes : CoordinateAxes)
    (certificates : List (MotionCertificate d)) : Bool :=
  0 < spec.cellTiles.size && 0 < spec.cellTiles[0]!.vertices.size &&
    certificates.all (spec.motionCertificateCheck axes) &&
    (List.range spec.cellTiles.size).all fun t =>
      (List.range spec.cellTiles[t]!.vertices.size).all fun e =>
        let target := spec.cellTiles[t]!.vertices[e]!
        certificates.any fun certificate =>
          let f := certificate.motion
          let image := f.numerator spec.cellTiles[0]!.vertices[0]!
          let ij := spec.candidateCell axes target (dividePoint image f.denominator)
          image + (spec.cellOffset ij.1 ij.2).scale f.denominator ==
            target.scale f.denominator

end Tessella.Exact.PeriodicSpec

namespace Tessella.Exact

open PeriodicSpec

@[expose] def squareMotionCoefficients : List (QuadraticInt 2 × QuadraticInt 2) :=
  [(q2 2 0, q2 0 0), (q2 0 1, q2 0 1), (q2 0 0, q2 2 0),
    (q2 0 (-1), q2 0 1), (q2 (-2) 0, q2 0 0), (q2 0 (-1), q2 0 (-1)),
    (q2 0 0, q2 (-2) 0), (q2 0 1, q2 0 (-1))]

@[expose] def triangularMotionCoefficients : List (QuadraticInt 3 × QuadraticInt 3) :=
  [(q3 2 0, q3 0 0), (q3 0 1, q3 1 0), (q3 1 0, q3 0 1),
    (q3 0 0, q3 2 0), (q3 (-1) 0, q3 0 1), (q3 0 (-1), q3 1 0),
    (q3 (-2) 0, q3 0 0), (q3 0 (-1), q3 (-1) 0), (q3 (-1) 0, q3 0 (-1)),
    (q3 0 0, q3 (-2) 0), (q3 1 0, q3 0 (-1)), (q3 0 1, q3 (-1) 0)]

@[expose] def squareMotions : List (LinearMotion 2) :=
  squareMotionCoefficients.flatMap fun p =>
    [rotationMotion p.1 p.2, reflectionMotion p.1 p.2]

@[expose] def triangularMotions : List (LinearMotion 3) :=
  triangularMotionCoefficients.flatMap fun p =>
    [rotationMotion p.1 p.2, reflectionMotion p.1 p.2]

end Tessella.Exact
