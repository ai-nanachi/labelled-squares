# Certificate format

All positions and mask bits refer to sites. Site 0 is at the upper left. A mask is the sum of 2^i over occupied sites i. The four-column snake starts at 0, goes right, then left on the next row, and so on. Products of moves are in time order. A signed letter is a one-based generator index, negated for its inverse. Omit zero when converting a path to a word.

## Twelve tiles

Each entry of [squares12.json](squares12.json) is `[mask, i, j, equation]` on four columns and three rows with eight tiles. Read the two descents in either order. An upper-case letter denotes the corresponding primed generator in Section 5. The lower gap reverses the order and direction of the half-turned upper edge. Hence a downward lower-gap step reads as the inverse of its primed symbol.

The comparison is an identity of cyclically reduced relators, up to rotation and inversion. [geometry.py](geometry.py) also checks the half-turns, strip normalization, both embeddings and the exterior permutations. [article.py](article.py) compares the printed strings with the stored input.

## The nine-tile strip

The object in [strip9.json](strip9.json) has four fields.

* `squares` lists 43 triples `[mask,i,j]`. For each source pair, put one negative letter for each step on the return path. Take the return steps in reverse order. The replay verifies equality with the nonempty cyclic classes of the full list of 192 squares.
* `squaresOfExchanges` lists two occupied masks. The corresponding squared exchanges are relators 44 and 45 for the order calculation. In the proof, 45 is the imposed square and 44 is its geometric conjugate. The stabilizer calculation does **not** impose these two relations.
* `commutator` lists signed relator numbers and conjugating words. A pair `[j,p]` is the product of the inverse of p, the signed relator j, and p. There are 84 conjugates of geometric relations, one positive copy of 45 and one negative copy of 45. No 44 is allowed. The entire product of 3980 letters cancels freely. Comparing the two distinguished conjugates gives the transporter.
* `levels` gives nine successive verification records. Each stage uses new generator and relator numbering.

### A stage

1. The first stage's `in` lists single relator numbers 1 through 45 in order. At later stages, `[r,k]` means lift row r of the previous stage by starting at point k. Word positions and marked points are zero-based. Letter and relation numbers are one-based.
2. Each `proof` record adds a row obtained using strictly earlier rows. Normalize by free and cyclic cancellation followed by the lexicographically first rotation of either orientation. A three-integer record `[s,i,r]` solves row r for the uniquely occurring letter i and substitutes it throughout s. A record `[s,[a,r,b],...]` turns the current word by a and row r by b. Turns in the second half start from the inverse word. The initial overlap has length floor(length(r)/2)+1. For current word AB and turned row AC, the new word is inverse(C) followed by B. A single source index just copies a known row.
3. Each `elim` pair names a pivot letter and a row solving for it. The row must involve only letters still available. Check that the remaining generators are exactly `alive`. Empty and non-pure rows are rejected.
4. The `base` and `paths` data supply right-coset representatives indexed by the ordered list of remaining points. The path to the base is empty. For every point i and positive active letter x moving i to j, freely reduce the word formed by the path to i, x, and the inverse path to j. Every nonempty word gets a new generator in point-then-letter order. Reverse transitions have inverse labels. A lifted row must end at its starting point. The section equations suffice for an upper bound even without proving a complete subgroup presentation.
5. The last stage instead uses `sq` for the index of the order-two equation on the last generator.

The expected bound is 9 × 8 × 7 × 6 × 5 × 4 × 3 × 2 × 2 = 725760. This is the independent index calculation in `verify9.py`. The distributed Lean proof obtains the same bound by the signed relations below.

### Signed exchanges

[splices.txt](splices.txt) encodes the shorter certificate. The 45 inputs
are as above. Letters a to v stand for the 22 generators, uppercase letters
for inverses. Each row gives a number, its word and two **earlier** row
numbers. An empty word or a repetition is rejected by [splices.py](splices.py).
The check tries cyclic conjugates and inverses of the parents and asks if
their product reduces cyclically to the proposed word, up to rotation and
inversion. The script also checks the displayed sign exponents, all
18 generator expressions, the eight squares, the sign's square, all 21
distant products and the seven adjacent products.

The Lean version uses [PairGluing](../src/PairGluing.lean) and
[Splice](../src/Splice.lean) with explicit orientations. Its three turn
keys have form `2 * offset + inversionBit`. After the two input turns,
multiply the inverse of the second word by the first and cancel adjacent
inverses. A nonzero trim specifies a further left rotation and reduction
before the final turn. Membership in the table is never an unchecked
assumption. [SignedChain](../src/SignedChain.lean) gives the general
order bound and [StripConsequences](../src/StripConsequences.lean)
checks that the relations imply its hypotheses.

## Full-board comparisons

[coordinates.py](coordinates.py) reads the two literal catalogues in [the Table.lean section of StripCore](../src/StripCore.lean) and reconstructs both from the physical grid. It evaluates the charge arrays on arbitrary ordered incoming labels. At thirteen it multiplies sparse Clifford polynomials over the field of three elements, using b_i squared equal to minus one. This differs from the Lean word-rewriting verifier and from the real site calculation.

[negative.py](negative.py) includes an unmodified control, 17 in-memory mutations and a positive cancellation control. [coordinates.py](coordinates.py) independently reverses a sign and checks that at least one physical equation detects the change. No input file is modified.


[intervals.py](intervals.py) verifies the three rule counts in Appendix E and checks both choices of order at all ranks up to 13 using the actual label lists. It also requires that removing the gap-type hypothesis fail on a control example.

## Unit slides

[circuits.py](circuits.py) reconstructs the vacancy tour from the paper.
It checks both permutations and the winding columns with a consistent
orientation of each pair. Its signed powers are used only to shorten
the displayed construction from a fixed initial board. The eight-slide
minimum for each column permits a separate initial placement per pair.

[shortest.py](shortest.py) validates the displayed obstruction and independently
counts shortest kernel words. For a word of length eight, split the word into
a first half and a reversed second half with identical endpoints. If either
half can be shortened, parity gives a replacement of length at most two.
The resulting two loops have length at most six, so both have trivial class
by Proposition 5. It suffices to enumerate all shortest four-step paths to
each labelled endpoint. This reasoning does not assume the shape classification.

At each endpoint compute the relative winding and sign against one fixed
reference path. Two paths give a kernel witness precisely when these winding
vectors agree and the signs differ. This follows from multiplicativity and
the classification of the kernel. Rigid symmetries of the board preserve
membership in the nonzero kernel, by naturality of the centre map and
invertibility of the symmetries. There are 77 orbits of three-vacancy sets.
Each result is compared with the predicted cross words. A direct final
check tests all 128 oriented words with the initial site used as the label.

The eight-slide minimum, the identification with the sixteen-slide
homology class and the full shape classification in Proposition 6 are
also theorems in Lean. The lower bound at eight uses no enumeration
of the shapes.

## Fixed starting positions

[solve.py](solve.py) is the link between the profile in [the supplement](../supplement/fixed.tex) to Theorem 7 and
the executable choice of a shortest word. It reads just the literal
tables in [Plans](../src/Plans.lean), [DoubleFork](../src/DoubleFork.lean)
and [SolverTable](../src/SolverTable.lean). It identifies the 560 ordered
triples, tests every move on the thirteen distinct tiles and checks the
return with integer positions. The pair tests compare every vertex of
the path to the actual initial positions. For each pair, one strictly
ordered initial coordinate must remain weakly ordered. This condition
is sufficient for the entire edge by linear interpolation. For the full
word the integer cube is negative, and the independent computation
modulo three yields 2. The exceptional word in the supplement is also read
back and checked directly. The table in [the explorer](../docs/index.html)
is compared with the solver if present.

[based.py](based.py) independently constructs an upper witness at every
triple. It performs a multi-source breadth-first search starting at the
forty crosses, using the first available shortest approach. Thus the
choice need not agree with the formal solver. For each of the 77 orbits
of starts it then checks a ball of radius one less than half the claimed
minimum. A key consists of the full labelled board and all integer
pair crossings. Missing coordinates are zero. Each tested edge to an
already visited key closes a loop with the reference path to that key.
After commuting disjoint moves and cancelling immediate inverses, the
checker tests the entire Clifford cube over the integers. Tree edges and
empty reduced loops require no sign calculation. The argument on the
lower-bound page for Theorem 7 justifies use of one reference per
key, even for walks that are longer than that reference.

[radius.py](radius.py) has no project imports. It derives its radii from
the formula, uses all 560 boards, a vertical ray, only the parity of the
sum of crossings, and a Clifford computation in characteristic three.
Since each edge reverses the checkerboard parity of the sum of occupied
coordinates, no edge joins sites at equal distance from the starting
state. In breadth-first order a neighbour can belong only to the preceding
layer or the next one. A neighbour in the preceding layer was processed
in the other direction. For paths with identical local histories,
each site's list records just the successive incident neighbours, in
base 17 with digits 1 to 16. There is no truncation. The initial state
fixes the directions by alternation at each site. To justify skipping
such a pair of paths one can move their common first event to the
front by commuting earlier events disjoint from both its sites,
then repeat on the suffixes. All other joins are tested by the
dual scalar row of the cube. On a closed word there are equally many
steps in increasing and decreasing directions, since each of the two
coordinate sums returns. In the unnormalized lift, each pair of factors
of √2 contributes 2, equal to −1 modulo three. These signs exactly
cancel the factors from decreasing moves. Thus the two scalar signs
remain distinct after reduction.

[rebuild.py](rebuild.py) regenerates the hints and the seven test words
of the formal lower proof in memory and checks them against
[Samples](../src/Samples.lean) and Summit0 through Summit8.
Every row of a proof table is checked independently by Lean. None of
the numerical programs supplies axioms to the proof. Five of the
targets use paths of length at most five, three use paths of length
at most seven, and the remaining target uses paths of length at most
eight. The resulting 18 tables cover 65,980 normalized half paths
of the required lengths. There are 674 exceptional lists with 1,377
paths and 741 unordered comparisons. A comparison is settled by a
nonzero winding, a shortening to less than eight, or a reduction to
one of seven checked loops of positive sign.

[negative_lengths.py](negative_lengths.py) adds thirteen failure tests.
Both lower-bound programs are required to reject attempts to increase
the minimum at a cross, a side exception, a blocked corner and a
three-corner start. Five further controls alter a word, its start, its
sign, a row of the printed table or an arrow in the supplement. Together
with [negative.py](negative.py) this gives thirty rejection tests. The four
further tests in [transcription.py](transcription.py) mutate printed rank
data, giving 34 altogether. In [shortest.py](shortest.py) the two bent
pairings are checked to form disjoint orbits of size 64 under the board
group, cyclic start and time reversal.
