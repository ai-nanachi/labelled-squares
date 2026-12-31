# Integral first homology of twelve and thirteen labelled squares in a four by four box

**Hikaru Nakashima** · Preprint · 31 December 2026 · Revision 1.5

[Paper (PDF)](paper/squares.pdf) · [Supplement (PDF)](supplement/fixed.pdf) · [Lean guide](PROOF.md) · [Reproduction](REVIEW.md) · [日本語](README.ja.md)

What information about a loop of moving squares disappears when we keep only their centres and allow the points to move freely? For twelve labelled squares the pair windings tell the whole story in first homology. For thirteen, a loop can have zero winding for every pair and still be nonzero in integral homology.

![Eight slides in four stages. The tiles at sites 1 and 9 alternately pass through site 5 and retrace their paths.](paper/cross.png)

## Check the problem statement

[Four-page reading guide](questions/question-en.pdf) · [Interactive guide](questions/index.html) · [日本語の対照表](questions/question-ja.pdf)

Start at [the open squares](questions/OpenSquares.lean#L17-L30). Only Mathlib is imported. Compare [the inequalities](questions/PrizeQuestions.lean#L22-L53) with [the proof that they describe the same space](questions/Touching.lean#L13-L102). Read [the two answers](questions/GeometricAnswers.lean#L14-L24) or [the coordinate version](questions/Readback.lean#L15-L32) before opening the longer development.

[Follow the two paths in Table 1](questions/strip.html) · [123 references to the proof text](questions/strip.md)

For the argument by hand, see [the four-factor calculation and the eight-slide loop](paper/squares.pdf#page=5), [the pair stabilizer criterion](paper/squares.pdf#page=9), [the twelve-label conclusion](paper/squares.pdf#page=12) and [the thirteen-label calculation](paper/squares.pdf#page=14).

## The result

The squares are open unit squares in a closed four-by-four box. They remain parallel to the axes, may touch at their boundaries, and must be disjoint. The centre map lands in the **ordered** configuration space of distinct points in the plane.

| Labels | First homology of the squares over ℤ | First homology of the points over ℤ | Kernel |
| ---: | --- | --- | --- |
| 12 | ℤ⁶⁶ | ℤ⁶⁶ | 0 |
| 13 | ℤ⁷⁸ ⊕ ℤ/2 | ℤ⁷⁸ | ℤ/2 |

In each row the centre map induces a surjection on integral first homology. The map of configuration spaces misses, for instance, any point configuration containing the origin. At thirteen labels even the two abstract integral groups are nonisomorphic. For an abelian coefficient group A the extra summand is A/2A. Both maps are isomorphisms over the rationals.

The [questions on the last slide](https://websites.umich.edu/jchw/SummerSchool2026/SummerSchoolSlides/SummerSchoolSlides-Wawrykow.pdf#page=60) ask for isomorphisms without specifying coefficients. The thirteen-label isomorphism fails over ℤ and holds over ℚ. For the distinction from the [unordered problem](https://arxiv.org/abs/2610.12633), see the commutator on page 6.

## Check the eight moves

Number sites 0–15 from left to right, beginning in the top row. Leave 4, 5 and 6 vacant. Move one tile into the next vacant site for each arrow.

    1 → 5 → 6       9 → 5 → 4       6 → 5 → 1       4 → 5 → 9

The numbers above are sites. Tile 1 follows the first and third paths, tile 9 the other two. Both return home. The point loop contracts by straight interpolation, while a sign distinguishes the square loop from zero. Eight single-tile unit slides are necessary. Counting the initial time and the direction, with labels named by their initial sites, gives exactly 128 shortest words.

For a given triple of vacancies, the minimum ranges from 8 to 18. [The supplement](supplement/fixed.pdf) proves the formula and explains the sixteen exceptions to the route through a cross. Download [the interactive explorer](docs/index.html) and open it locally in a browser to try all 560 triples. It works offline in English and Japanese.

## Verify the claims

The [replay menu](questions/README.md) offers a choice of claims. For the original development see [the two answers in Lean](src/CentreTheorem.lean), [the eight-slide class](src/StarClass.lean), [the count](src/InitialCounts.lean) and [the fixed-board result](src/ClosedForm.lean).

Use Python 3.10 or newer in the root of the extracted tree. The first two commands need only the Python standard library. For the third, see [how to set up Lean, Mathlib and the independent checker](TOOLCHAIN.md).

```text
python -B verify.py --sources-only
python -B check_tables.py
python -B check_questions.py --scope all --negative --bin /path/to/lean/bin --packages /path/to/.lake/packages
```

The checks cover the imported modules, the printed data and the words used in the explorer. The full command additionally elaborates the proofs and checks the exported declarations with Lean4Lean. See [the verification record](CHECKS.md) for the two builds. [The guide](PROOF.md) distinguishes the statements, proof certificates and optional visual checks.

## Citation and scope

Please cite the author and manuscript title above, with the exact revision used for the code. Machine-readable metadata are in [CITATION.cff](CITATION.cff). Contact details are on the first page of the paper.

**Disclosure.** OpenAI GPT-6.3 Astra was the main AI contributor. Google Gemini Neon and Grok 4.7 (SpaceXSI, formerly xAI) assisted with review and auditing.

[Criterion for arbitrary coefficients](../answers/coefficients/README.md) · [Licence for text and original figures](../LICENSE-ARTICLES.md) · [Licence for Lean](../LICENSE-LEAN.md)
