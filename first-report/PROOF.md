# Centre maps for twelve and thirteen labelled squares

Formal proof guide · 31 December 2026 · Lean 4.37.0-rc1 and Mathlib

## Before importing the proof

See [the question files](questions/README.md). Start with [the geometric statement](questions/OpenSquares.lean) and [the inequality statement](questions/PrizeQuestions.lean). Neither imports any existing puzzle module. [Touching](questions/Touching.lean) proves equivalence, including every boundary case. The rest of this document describes the original development and its separate 420-target replay. For the full 473-target replay use [check_questions.py](check_questions.py) with the option --scope all.

### Two descriptions of the same tiles

In [SquareGrid](src/SquareGrid.lean), `LabelledSquare.SF` stores the lower corners in real coordinates. In [PrizeQuestions](questions/PrizeQuestions.lean), `FourByFourQuestion.SF` stores centres as complex numbers. In [Coordinates](questions/Coordinates.lean), `translate` adds half a unit on both axes and `sameMap` identifies the point maps through that homeomorphism. All labels are kept. The names `Q12` and `Q13` ask for an abstract additive isomorphism. The name `onH₁` specifies a particular homomorphism. See [Answers](questions/Answers.lean) for both assertions, and [GeometricAnswers](questions/GeometricAnswers.lean) for the formulation with open subsets of the plane.

## Direct answers

In [CentreTheorem](src/CentreTheorem.lean), start at
`LabelledSquare.Statement.ordered_answers`. It compares the two abstract
**integral** first homology groups for each number of labels. Its result
at thirteen applies to every candidate isomorphism. More strongly,
`no_embedding_thirteen` rules out even an injective homomorphism from
the square group to the point group. For the actual induced maps see
`positive_twelve` and `exact_thirteen`.

In the split layout import `CentreTheorem` for those results. In the
compact layout import `CentreMap`. The separately described solver and
the fixed-board minima are supplementary. For just the core including
the shortest obstruction and the unit columns, use `--core-only`.

## Integral result

The entry point is [CentreTheorem.lean](src/CentreTheorem.lean). The namespace
is `LabelledSquare.Statement`. For n labelled axis-parallel open unit squares
in the closed box [0,4]², take their centres and regard the result as an
ordered configuration of n distinct points in the whole complex plane.
Touching square boundaries are permitted. The map induced on **first
singular homology with integer coefficients** has the following form.

| Labels | Square space | Point space | Induced map |
| ---: | --- | --- | --- |
| 12 | ℤ⁶⁶ | ℤ⁶⁶ | Identity in winding coordinates |
| 13 | ℤ⁷⁸ ⊕ ℤ/2 | ℤ⁷⁸ | Projection onto the first factor |

* `formula` is the coordinate formula for the continuous map. See
  [Thirteen.lean](src/Thirteen.lean) for the definitions of both spaces.
  Square positions are lower corners. A centre is obtained by adding ½ to
  each of its two coordinates.
* `normal12` and `normal13` equate the actual induced homomorphism in these
  coordinates to the identity and the projection, respectively.
* `positive_twelve` gives both bijectivity and the categorical isomorphism.
* `exact_thirteen` proves surjectivity, specifies the two elements of the
  kernel, and proves nonvanishing and order two for the sixteen-slide class.
  `identifies` sends this class to (0,1) in the splitting `split13`.
* `centre_classification` is a single statement combining both map
  descriptions and the two point-space ranks. The independent statement
  `LabelledSquare.Classification.integral_classification` gives the two
  source groups directly.

The kernel computation concerns the class in first homology. The proof also
contracts the *projected* loop of centres through configurations of points.
It makes no assertion that traversing the original square loop twice is
nullhomotopic in the square space.

## Sharp length in unit slides

**Eight slides suffice, and fewer are impossible.** A move sends one
tile to an orthogonally adjacent vacant site. Each slide changes a single labelled position.

Number sites by column plus four times row, starting from zero.
Vacate 4, 5 and 6 and label all other tiles by their starting sites.
The two tiles at 1 and 9 pass through 5 in turn.

    1 → 5 → 6      9 → 5 → 4      6 → 5 → 1      4 → 5 → 9

* [StarWord](src/StarWord.lean) verifies the eight moves and their
  negative sign. [StarClass](src/StarClass.lean) proves the projected
  loop contractible, with the same nonzero integral homology class in
  the square space as the sixteen-slide commutator.
* [GridHexagon](src/GridHexagon.lean), [MissingCorner](src/MissingCorner.lean)
  and [SixSteps](src/SixSteps.lean) prove the short-loop lower bound
  by filling every six-edge circuit with two or three squares.
* [LeastSlides](src/LeastSlides.lean) proves
  `LabelledSquare.Shortest.eight_is_least` for the actual centre map.
  The minimum is over **all** legal starting boards and label orders.
  The proof of vanishing below eight holds for every number of labels.
  [UnitColumns](src/UnitColumns.lean) proves the same minimum for each
  unit winding column at twelve and thirteen labels when the initial
  arrangement may be chosen separately for each pair.

This length is a count of individual grid slides. Arbitrary continuous
paths and parallel movements have no associated minimum in this statement.

## The 128 shortest kernel words at thirteen labels

A word lists ordered pairs of site numbers. We distinguish the initial time
and the direction of time. Renaming the tiles does not change a word.
For **nonzero integral classes killed by taking centres**, [OptimalShapes](src/OptimalShapes.lean)
proves that length-eight words are exactly the bent crosses. At any of the
four interior sites, partition its four neighbours into two disjoint pairs
making right angles there. Two tiles alternate through the centre, crossing
between the sites in their assigned pairs and then returning. There are
four centres, two pairings, two time directions and eight starting times.

[EveryStart](src/EveryStart.lean) relates the bent-cross condition to the
actual labelled starting board. It proves that for **every legal closed**
eight-slide word on that board, the class is the unique nonzero element
of the kernel if and only if the word is a bent cross.
[InitialCounts](src/InitialCounts.lean) counts all 560 sets of three vacancies.

| Initial vacancies | Sets | Words per set |
| --- | ---: | ---: |
| Centre and two perpendicular arms of a cross | 16 | 2 |
| Centre and opposite arms, or any three arms | 24 | 4 |
| All other triples | 520 | 0 |

The namespace is `FourByFour.Schedule`. Start at `total_words`, `any_labels`,
`by_board` and `histogram`. The computation in [TreeCert](src/TreeCert.lean)
splits an exhaustive search by the first three swaps. [Credits](src/Credits.lean)
justifies the pruning rules. Only eight example words require direct
realization. [RealOrbit](src/RealOrbit.lean) proves invariance of the
kernel condition under shifting time and reversing the word by working
with the image of a loop in singular chains modulo boundaries.

## Point contraction and a loop on every initial board

[NoCrossing](src/NoCrossing.lean) proves that **all 128** shortest
kernel words give based nullhomotopic point loops. Every strict order of
two initial coordinates persists weakly along the path. In
[StraightFill](src/StraightFill.lean) a single linear interpolation
contracts the loop of points while fixing its base point.

[TransferBound](src/TransferBound.lean) transports the actual nonzero
class to a different starting board. [DoubleFork](src/DoubleFork.lean)
gives additional length-twelve loops and [Plans](src/Plans.lean) gives a
path for every vacancy triple. No label order is prescribed. The
endpoint of each approach and the return of the labelled squares
are checked in the proof. The resulting distribution is as follows.

| Constructed length | 8 | 10 | 12 | 14 | 16 | 18 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Initial vacancy triples | 40 | 144 | 216 | 116 | 40 | 4 |

In [BoardPlan](src/BoardPlan.lean), `all_boards` proves these upper
bounds and `exact_first_two` proves optimality for the first two columns.
[BoardProfile](src/BoardProfile.lean) proves the counts.

## Exact minimum for every labelled starting position

[ClosedForm](src/ClosedForm.lean) states `closed_formula` for any labelling of
thirteen sites. [DistanceTheorem](src/DistanceTheorem.lean) defines the actual
set of lengths by a nonzero class in singular homology and its vanishing
centre image. The six columns above are **exact minima**, with the last
column attained precisely at three vacant corners (`corners_only`).

Number sites 0 to 15 in row-major order. For each of the four interior
centres add the three Manhattan distances of the holes to its five-site
cross. Minimize these four sums. If the holes are a corner and its two
neighbours, use 2 instead. Call this number d. The answer is 8 + 2d
except for 16 triples, when it is 12 instead of 14. These triples
contain both corners on one side and one of the two intervening sites
or the site immediately inward from either. The definitions `shortSide`
and `slideNumber` use no certificate data.

[NineRoots](src/NineRoots.lean) reduces all the lower bounds to nine
triples by transport along short paths and reflection. The reduction
uses naturality of the true centre map and the unique nonzero class
of order two. It is independent of the encodings used for the search.
[Bisect](src/Bisect.lean) constructs two normalized paths to the same
labelled endpoint from a hypothetical shorter obstruction.
[SharedEnd](src/SharedEnd.lean) rules out a common final slide exposed
by moving independent slides past one another. [Tickets](src/Tickets.lean)
assigns the remaining possibilities to explicit sets of alternatives.
Every computed selector must be justified by an exposed slide or by
membership in the set it selects. A collision cannot omit a comparison.
[TicketSound](src/TicketSound.lean) checks the comparison witnesses.
The seven residual sample loops in [Samples](src/Samples.lean) are
tested using the Clifford sign, whose necessity is proved in
[TestSign](src/TestSign.lean). [AllNine](src/AllNine.lean) assembles the
nine lower bounds. The alternative search over lifted states in the
accompanying manuscript is independent of these Lean computations.

## Solver for prescribed vacancies

Use `solve` in [SolverTable](src/SolverTable.lean). Its input is a **strictly
increasing** list of three vacant sites in row order, starting at 0. Its
output is a list of slides `(occupied site, empty site)` in time order,
wrapped in `some`. All other inputs return `none`. Both claims are checked.

```lean
import OneSite
open FourByFour.Schedule

#eval solve [0,3,5]
#eval slideNumber [0,3,12]
#check all_guarantees
```

For the compact layout change the import to `ShortestPrograms`. The last
example before `#check` evaluates to 18. The first gives a twelve-slide
loop, even though reaching a cross, doing the eight-slide loop and
returning would take fourteen slides.

[ToCross](src/ToCross.lean) proves that `cost` really is the minimum
number of slides needed to reach any board supporting an eight-slide
obstruction. [RealSolver](src/RealSolver.lean) verifies the chosen loops,
including the two types of circuits and the approach paths.
[OneSite](src/OneSite.lean) concludes with `all_guarantees`. The following
claims hold simultaneously for the returned word, at any labelling.

* Every move is legal and every square returns to its own starting site.
* The class in integral first homology is nonzero and the induced map kills it.
* No shorter unit-slide word at this start has those two properties.
* Each square stays within one unit of its initial centre in maximum norm
  at every time. Equality is attained. The first completed step gives the
  same lower bound for any nonempty slide word.
* Straight interpolation contracts the projected point loop relative
  to the base point. Only the centres need to remain distinct during
  the contraction. The square loop itself cannot contract.

These minima concern the specified unit slides. They put no lower
bound on the number of arbitrary continuous motions or on the order
of a class in the fundamental group.

## Relabelling and general coefficients

The statement [AnyGroup.full_result](src/AllCentres.lean) works with **any
abelian group G** as a constant coefficient object in Mathlib's singular
homology functor. Let 2G be the image of doubling on G. Then

| Labels | Square space | Plane point space | Kernel |
| ---: | --- | --- | --- |
| 12 | G⁶⁶ | G⁶⁶ | 0 |
| 13 | G⁷⁸ ⊕ G/2G | G⁷⁸ | G/2G |

These are additive group descriptions. Both induced maps are surjective.
For thirteen labels, the class of the sixteen-slide walk with coefficient
a is exactly (0, a mod 2G). The centre map is an isomorphism precisely
when every element of G is twice an element of G. In particular both
maps are isomorphisms over the rationals. With two-element coefficients
the thirteen-label map drops a single coordinate, leaving 78 out of 79.
See [EveryCoefficient](src/EveryCoefficient.lean) and [Fields](src/Fields.lean).

The splitting is equivariant. Relabelling permutes the pair windings and
preserves the binary coordinate. See [LabelAction](src/LabelAction.lean)
and [AllCentres](src/AllCentres.lean). [COEFFICIENTS.md](COEFFICIENTS.md)
explains the direct proof for arbitrary abelian groups.

The vector space statements use the scalar action induced by actual
multiplication of each singular simplex coefficient. [ScalarAction](src/ScalarAction.lean)
identifies this action with the Mathlib change-of-coefficients map.
[Dimensions](src/Dimensions.lean) constructs linear equivalences, computes
the four vector space dimensions over every field, and identifies the
coordinate omitted by the map in characteristic two.

## Three routes through the proof

1. [The short obstruction](STRUCTURE.md) uses the sixteen concrete slides
   and the Clifford invariant. It proves noninjectivity for thirteen labels
   without the long finite presentation.
2. [The comparison](COMPARISON.md) uses two explicit inverse maps to
   identify the singular groups of square motions with the groups from
   the finite computation. It works with singular chains from the start.
3. [The map to the plane](WINDING.md) constructs the angle cocycles, proves
   that they recover the formal coordinates and bounds all point cycles
   using an elementary sweep of crossings. This supplies the missing
   upper bound on the target groups without appealing to a presentation
   of the pure braid group.

The finite proof sources from StripCore through LoopsAndCycles retain the
original module names in section markers. Twelve common initial modules are
included only once. Explicit noncomputable annotations avoid compiling
executable code for large equation lists. See [GridCensus](src/GridCensus.lean),
[VectorTest](src/VectorTest.lean) and [PairGluing](src/PairGluing.lean) for
vacancy compression, interval identities and equation replay.

## Four compact arguments

* [SignedChain](src/SignedChain.lean) proves an order bound from the
  relations of adjacent transpositions up to one central involution.
  [Splice](src/Splice.lean) proves the two-row deduction rule.
  [PairGluing](src/PairGluing.lean) lists 626 applications, each with
  parents already checked. [StripConsequences](src/StripConsequences.lean)
  verifies the signed laws and the generation of all 22 letters.
  [StripIndex](src/StripIndex.lean) connects them to physical squares
  and the single corner assumption. No computation of a full group
  multiplication table is needed.


* [Independent](src/Independent.lean) proves that two explicit circuits
  suffice to position every ordered pair. The fourteen-move circuit cycles
  the thirteen labels. Following it by the four-step exchange fixes site
  zero and cycles the other twelve. The 78 approach words are unnecessary.
* [VectorTest](src/VectorTest.lean) proves three interval identities and
  checks the 357 equations against them. They include zero-length moves.
  The interleaving identity requires opposite types of gap.
* [GridCensus](src/GridCensus.lean) uses a lookup tree with a checked
  traversal equal to the full table. Only full equality at a leaf
  certifies membership. There is no reliance on the order of the keys.

The full audit checks the signed calculation and all the singular homology results. To save the
portable proof file, pass `--save-export` and a new output file name.
The verifier refuses to overwrite an existing export.

## Reproduction

Use Python 3.10 or later. [Toolchain and replay](TOOLCHAIN.md) gives a setup recipe, the source of each tool and a way to check the two 473-target builds. The commands below reproduce the smaller 420-target development. The following dependencies must already be built.

- Lean 4.37.0-rc1, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.
  Place the corresponding leanexport and lean4lean beside the Lean binary.
- Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

From the extracted directory run

```
python -B verify.py --sources-only
python -B verify.py --bin /path/to/lean/bin --packages /path/to/.lake/packages
```

The first command checks file digests, rebuilds the compact source in
memory and checks that each audit entry point imports all its modules. The second also elaborates the Lean files, inspects the
transitive export and passes it to Lean4Lean. The packages directory must
contain mathlib and its dependencies. Alternatively, omit `--packages` and
supply the prebuilt dependency paths in LEAN_PATH. The verifier downloads
nothing. It works in an empty temporary folder, on one thread, with warnings
treated as errors. No prebuilt object files from this project are needed.

The default builds 25 modules. The `--split` option builds 170 individual
modules. The compact and split modes use the same proofs. The compact
generator changes imports and introduces sections around the small files.
The declaration order, count and export digest can differ across modes.
Use `--lean-only` to skip the second kernel explicitly.

Use `--core-only` to check the 226 core declarations through the
minimum-length result and winding columns, omitting the classification
of all shortest words. It works with both layouts.

The 420 named audit targets are listed in [audit_export.py](audit_export.py).
The verifier requires exactly the axioms `propext`, `Classical.choice`, and
`Quot.sound` in the transitive export. It rejects unsafe declarations and
unrecognized opaque constants. The two admitted library opaque declarations
are `Lean.opaqueId` and `String.Internal.append`. Stored logs concern the
runs named in them. They are supplementary and cannot substitute for local
verification.
