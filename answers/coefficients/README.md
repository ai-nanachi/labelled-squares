# Isomorphic groups, noninjective centre map

[日本語](README.ja.md) · [The two answers](../en.md) · [First report, Appendix H](../../papers/A1/squares.pdf#page=29)

For thirteen squares, the two integral homology groups differ by a summand of order two. If we change coefficients, can the two groups become isomorphic while taking centres still loses information?

**Yes.** Take as coefficient group A all infinite binary sequences, with addition modulo two in each position. No topology on A is involved. The configurations still have their usual topology.

## Two ways to send 79 columns to 78

Write S and P for the first singular homology groups of the square and point spaces, with coefficients in A. The first report [identifies the centre map with a projection](../../first-report/questions/WithCentres.lean#L45-L52). In general its target is A⁷⁸ and its kernel is C = A/2A. For binary sequences, doubling gives zero. Thus C is A itself.

In [these coordinates](../../first-report/src/Fields.lean#L48-L56) an element of S is an array of 79 columns, each an infinite binary sequence, and P has 78 columns. Number columns and rows from zero.

| Operation | What happens to the entry in column zero of the first row? | Can we recover the input? |
| --- | --- | --- |
| Take centres | The entry is discarded with the rest of its column. | No |
| Read by rows, then fill by rows | The entry remains at the start. | Yes |

To [read n columns as a single sequence](BinarySequences.lean#L15-L24), divide the position k by n. Its quotient is the row and its remainder the column. Addition is entrywise, so this bijection is an additive isomorphism. Read the 79 columns this way and invert the operation for 78 columns. This proves [the abstract comparison](BinarySequences.lean#L30-L34).

The centre map sends every array supported in column zero to zero. For example, take a single 1 in the first row of that column. [The Lean proof of noninjectivity](BinarySequences.lean#L36-L41) uses the equivalent observation that the constant sequence of ones has no half.

## Which coefficient groups have this property?

Here is a short argument for an arbitrary abelian group A. In the quotient C = A/2A let V be the image of A[2], the subgroup killed by doubling. Thus V consists of the classes in C that have a representative killed by two. Both V and C are vector spaces over the field of two elements.

**Criterion.** The groups S and P are isomorphic and the centre map is noninjective precisely when all three conditions hold.

1. C is nonzero.
2. V is infinite dimensional.
3. dim C ≤ dim V.

**Proof.** For any abelian group X write V(X) for the image of X[2] in X/2X. This construction respects isomorphisms and finite direct sums. Also V(C) = C. By the splitting, an isomorphism S ≅ P would therefore imply

$$V⁷⁸ ⊕ C ≅ V⁷⁸.$$

If C is nonzero, equality of dimensions forces the second and third conditions. Conversely those conditions give the displayed isomorphism by choosing bases.

It remains to lift that isomorphism. Choose a vector space section of the surjection A[2] → V and a projection C → V that fixes V. The composite A → C → V is a left inverse to the inclusion of this chosen copy of V in A. Thus A ≅ V ⊕ K for some K. Adding K⁷⁸ to both sides of the display gives S ≅ P. The kernel of the centre map is C, which proves the first condition and completes the argument. ∎

This explains why a single binary digit gives a different answer. With A equal to the two-element field, V has dimension one, and the two groups have different finite orders. With integer coefficients V is zero even though C has order two.

## Reading the general answer in Lean

[Three-page note](coefficient-note.pdf) · [TeX source](coefficient-note.tex) · [Verification records](../CHECKS.md)

1. [The literal question](../../first-report/questions/OpenSquares.lean#L17-L30) asks whether there exists an isomorphism. [The criterion for the centre map](../../first-report/questions/Answers.lean#L22-L33) appears separately.
2. Form [the quotient C and the subgroup killed by two](BinaryPart.lean#L21-L30), then take [the image V](BinaryPart.lean#L48-L61). For A = ℤ/4 the element of order two is a double, so V is zero even though A[2] is nonzero.
3. [Choosing representatives](BinaryPart.lean#L79-L98) and [transporting the direct summand](BinaryPart.lean#L186-L196) are the main steps of the argument. [The algebraic criterion](BinaryPart.lean#L232-L244) works with any positive finite number of copies in place of 78. This file imports only Mathlib.
4. [The passage back to squares](WhichCoefficients.lean#L18-L44) treats the existence of an isomorphism and the failure of injectivity separately. [Theorem answer](WhichCoefficients.lean#L46-L53) states when they occur together. Dimension here is the cardinality of a basis, possibly infinite.
5. [The final comparison](WhichCoefficients.lean#L55-L76) answers both questions. For twelve squares the groups are always isomorphic. For thirteen they are isomorphic precisely when doubling is onto or V and C have equal infinite dimension. Lean states only the inequality dim C ≤ dim V, since the other follows from V ⊆ C.

Even for field coefficients the distinction matters. Over an infinite field of characteristic two the additive groups are isomorphic, but the dimensions over that field are 79 and 78. The additive isomorphism need not respect scalar multiplication by elements of that field.

## Replaying the checks

In this directory of the extracted reader, use the first report’s [pinned compiler and dependencies](../../first-report/questions/README.md). The commands check the algebra alone, the complete criterion applied to the square spaces and [the binary-sequence example](BinarySequences.lean), respectively. The second check includes the first.

~~~
python -I -B verify_criterion.py --algebra --bin BIN --packages PACKAGES
python -I -B verify_criterion.py --bin BIN --packages PACKAGES
python -I -B verify_sequences.py --bin BIN --packages PACKAGES
~~~

The full criterion check builds 28 modules from source, checks ten targets and their dependencies in Lean4Lean and rejects four deliberate changes of type. The sequence example has four targets and three such controls. Each command can be run independently.
