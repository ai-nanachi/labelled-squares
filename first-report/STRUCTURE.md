# Guide to the stand-alone subproof for thirteen labelled unit squares in a four by four box

[Reader entry points](questions/README.md) cover both original questions and the supplementary metric. This page maps the original proof files.

**Proof guide · 31 December 2026 · Lean 4 + Mathlib**

## What to check

Start at the end of [Thirteen.lean](src/Thirteen.lean). The theorem
`LabelledSquare.Statement.negative_thirteen` says the map on **integral
first singular homology** that replaces each of thirteen labelled
open unit squares by its centre is not injective and is not an isomorphism.
`genuine_kernel` gives a nonzero element of the kernel. The map's
coordinate formula is itself a checked theorem.

The source space records all 13 lower corners, with the subspace
topology. The tiles are contained in the closed box [0,4]² and are
pairwise disjoint as open sets. Touching edges are allowed. The
target is the space of injective functions from Fin 13 to the
complex numbers, with the subspace topology. No square size is
imposed there. The functor is Mathlib's singular homology with the
coefficient object ℤ in AddCommGrpCat.

The conclusion concerns this specific map. The calculation of the
abstract group, the exact order of this class and the twelve-square
isomorphism are separate questions. None is assumed in this proof.

## The route through the code

* [Witness](src/Witness.lean) supplies the legal sixteen-slide word and
  the initial labelling. Number sites by column + 4 times row. Two
  four-step exchanges followed by their inverses return all labels.
* [TrackCell](src/TrackCell.lean) and [RealMotion](src/RealMotion.lean)
  keep every time of the actual motion in the grid and in the original
  open-square space. The centre difference is the affine polygonal
  motion used in [DirectAngle](src/DirectAngle.lean). Its winding is
  computed by a continuous lift. This checks the sign convention, but
  the proof that the projection is nullhomotopic does not require it.
* [Chamber](src/Chamber.lean), [PlaneCheck](src/PlaneCheck.lean)
  and [ThirteenPath](src/ThirteenPath.lean) prove a stronger fact about
  the projected loop. Each pair has a fixed weak coordinate order
  along the entire path. A single auxiliary array makes all the chosen
  inequalities strict. Straight contraction plus a positive interior
  bump times this array gives a based contraction through distinct
  points. This contraction takes place only after forgetting the tile
  size.
* [CircleMap](src/CircleMap.lean) descends the based homotopy through
  the interval with endpoints identified. [SingularEdge](src/SingularEdge.lean)
  identifies the induced class with the actual one-simplex and proves
  its image is zero. [SquareGrid](src/SquareGrid.lean) proves that the
  inclusion of the grid in the square space is a homotopy equivalence.
* [Signal](src/Signal.lean) uses the explicit operators over three
  elements in SpinCore through Obstruction. The abelian group of
  labelled-loop operators is proved commutative. Cubing kills the
  one-tile face relation, while the witness acts nontrivially. A
  choice of paths from the base vertex assigns consistent values to
  non-closed edge paths, with zero on other components.
* [Corners](src/Corners.lean), [LocalEdge](src/LocalEdge.lean) and
  [LocalFlat](src/LocalFlat.lean) verify the two kinds of elementary
  square on every carrier. [BoxCost](src/BoxCost.lean) proves that the
  resulting sum between two corners satisfies the triangle law.
* [Dyadic](src/Dyadic.lean) and [Perimeter](src/Perimeter.lean)
  prove that sums on sufficiently fine dyadic subdivisions stabilize
  exactly, and that all continuous squares satisfy the perimeter
  identity. The two-point function itself may be discontinuous.
* [SimplexTest](src/SimplexTest.lean) parametrizes every singular
  triangle by a square, including the collapsed side and all signs.
  [SingularValue](src/SingularValue.lean) descends the resulting
  cocycle to Mathlib's singular homology. [OneStep](src/OneStep.lean)
  and [Detected](src/Detected.lean) compute it on the physical path.
  Thus nontriviality in the square space does not rely on an informal
  appeal to cellular comparison or to abelianization of the pure braid
  group.
