# Hard squares and configuration spaces

Hikaru Nakashima · 31 December 2026 · 2026-v15 · [日本語](README-ja.md)

## What changes between twelve and thirteen squares?

Move labelled open unit squares in a closed four-by-four box. Keep the sides parallel to the box and allow boundary contact. Which loops become invisible when we retain only their centres?

**Theorem 1.** On integral first homology, taking centres is an isomorphism for twelve squares. For thirteen it is surjective with kernel ℤ/2. Both maps are isomorphisms over the rationals.

[First report 1.5](papers/A1/squares.pdf) · [One-page answer](answers/hard-squares-answer-en.pdf) · [The 560 vacancy triples](papers/A1b/fixed.pdf) · [Other coefficients](answers/coefficients/coefficient-note.pdf)

[Slide 60](https://websites.umich.edu/jchw/SummerSchool2026/SummerSchoolSlides/SummerSchoolSlides-Wawrykow.pdf#page=60) leaves the coefficients implicit. For thirteen squares, number the sites in row order starting at zero and leave 4, 5 and 6 vacant. In the eight slides below every tile returns home and all pairwise windings vanish. The class of this loop generates the kernel.

    1 → 5 → 6    9 → 5 → 4    6 → 5 → 1    4 → 5 → 9

## Reading the theorem in Lean 4

1. [Open squares and the original question](first-report/questions/OpenSquares.lean)
2. [Boundary contact and the coordinate model](first-report/questions/Touching.lean)
3. [Answers over the integers, rationals and the field of two elements](first-report/questions/GeometricAnswers.lean)
4. [The induced map on first homology](first-report/src/CentreTheorem.lean)

[Statement guide](first-report/questions/question-en.pdf) · [Reproduction](VERIFICATION.md) · [Proof coverage](SCOPE.md)

## Reading paths

[Collected volume](hard-squares-collected-papers-2026-v15.pdf) · [Full titles and pages](CONTENTS.md) · [Edition and citation](EDITION.md)

For the geometry of shortest words, [A2](papers/A2/sharp.pdf) compares two regions for the centres and [A3](papers/A3/twelve-patterns.pdf) classifies the shortest words at each start. [C4](papers/C4/pivots.pdf) gives the final higher ranks for twelve tiles. F1–F4 assume external comparison results with integral coefficients. The examples in [F5](papers/F5/threshold.pdf) are independent of those assumptions.

## Which file to open

- `labelled-squares-r1.5.zip` contains the first report, supplement, coefficient note, short answers and their proof files.
- `hard-squares-reader-2026.zip` is this reader. Extract it with its directories intact and open [the index](index.html) for all 48 papers.
- `hard-squares-proofs-2026.zip` contains the sources, verification materials and commands for the collection. Its first-report ZIP is identical to the standalone file.

The [scope table](SCOPE.md) distinguishes the formal proof of the two original answers from local checks in later articles. Use the papers for arguments outside the listed statements.

## Appendices

[All 28 interactive figures](figures.html) have English and Japanese versions in the reader edition. Thirteen offer an in-page language switch. The other fifteen link to separate pages.

[Eight slides and 28 figures](index.html#appendix) · [Guide to the controls](figures.html) · [Lean index](answers/lean/index.html?lang=en) · [Statement guide](answers/check-en.html) · [Coefficients](answers/coefficients/index.html)

**Disclosure.** OpenAI GPT-6.3 Astra was the main AI contributor. Google Gemini Neon and Grok 4.7 (SpaceXSI, formerly xAI) assisted with review and auditing. Grok also helped draft selected Lean proofs.

[Articles and original figures](LICENSE-ARTICLES.md) · [Lean sources](LICENSE-LEAN.md)
