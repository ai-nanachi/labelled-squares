# Checking the question before checking the proof

[Annotated source](index.html) · [日本語](README.ja.md) · [Paper, Appendix I](../paper/squares.pdf#page=30) · [Supplement](../supplement/fixed.pdf)

For an independent first reading, put [slide 10](https://websites.umich.edu/jchw/SummerSchool2026/SummerSchoolSlides/SummerSchoolSlides-Wawrykow.pdf#page=10) and [slide 60](https://websites.umich.edu/jchw/SummerSchool2026/SummerSchoolSlides/SummerSchoolSlides-Wawrykow.pdf#page=60) of N. Wawrykow's lecture next to [OpenSquares.lean](OpenSquares.lean#L17-L30). You can read the entire question before opening any file that imports the solution.
## Two coordinate conventions

[SquareGrid](../src/SquareGrid.lean) uses `LabelledSquare.SF` for lower corners. [PrizeQuestions](PrizeQuestions.lean) uses `FourByFourQuestion.SF` for the centres. In [Coordinates](Coordinates.lean), `translate` adds 1/2 in each coordinate and `sameMap` checks compatibility with the point maps. The questions `Q12` and `Q13` concern abstract group isomorphisms. For the specific induced homomorphism see `onH₁` and [Answers](Answers.lean). [Set up the tools](../TOOLCHAIN.md)

## A reading order

1. **Geometric formulation.** [OpenSquares](OpenSquares.lean#L17-L30) defines open unit squares inside the closed box. Their interiors are disjoint. Positions can vary continuously. The centres are indexed by `Fin n`. Forgetting the labels would change the problem.
2. **Coordinate formulation.** [PrizeQuestions](PrizeQuestions.lean#L22-L53) defines the ordered tuples by weak inequalities. One coordinate gap of at least one suffices. The ordered point space has no box. Both files import only Mathlib.
3. **Equivalence.** [Touching](Touching.lean#L13-L102) proves the two wall and overlap tests. A common point forces each gap below one. Conversely, if both gaps are below one the midpoint lies in both squares. This proves the predicates equal for all n and the questions equivalent for any coefficient group. [Conventions](Conventions.lean) tests an edge, a wall, a swap of labels, a diagonal overlap and a point outside the box.
4. **Answers.** The two readings give [GeometricAnswers](GeometricAnswers.lean#L14-L24) and [Readback](Readback.lean#L15-L32). The latter writes out the type again, with components taken after complex subtraction. The three applications use no rewriting. The notation `Nonempty (… ≃+ …)` means that an additive equivalence exists.
5. **The actual map.** [Coordinates](Coordinates.lean#L85-L119) identifies the corner and centre domains by translation. The triangle of maps commutes by definition. [WithCentres](WithCentres.lean#L21-L70) passes to homology. [Answers](Answers.lean#L17-L79) treats existence, the particular map and coordinate forms separately.

| Coefficients | Twelve labels | Thirteen labels | Kernel of the second map |
| --- | --- | --- | --- |
| ℤ | isomorphic | nonisomorphic | ℤ/2 |
| ℚ | isomorphic | isomorphic | 0 |
| 𝔽₂ | isomorphic | nonisomorphic | 𝔽₂ |

There is no coefficient printed on the two questions. For arbitrary abelian A the first map is an isomorphism and the second is onto with kernel A/2A. Its being an isomorphism is equivalent to surjectivity of doubling on A. No general assertion about arbitrary *abstract* groups with arbitrary coefficients is inferred from failure of injectivity.

## From the space to a metric question

The grid first enters as a method of proof and in the separate slide metric. [EightSlides](EightSlides.lean#L18-L85) displays the word, maps its class to the geometric domain and checks that shorter closed words have zero class. [PrescribedStart](PrescribedStart.lean#L24-L56) describes legal motion by a relation and proves agreement with the executable rule. The hypotheses of [every_start](PrescribedStart.lean#L144-L151) ask only for a list of thirteen distinct sites numbered 0–15.

Check the two lists of exceptional boards in [lines 104–117](PrescribedStart.lean#L104-L117). Four corner blockages affect the distance to a cross. A different set of sixteen triples saves two slides on the round trip. [StraightGap](StraightGap.lean#L66-L127) proves the same word is shortest and keeps a separation of at least one third between centres during straight contraction. The stronger parameter-dependent bound is max(s, 1 − 2s) for 0 ≤ s ≤ 1. See [the supplementary argument](../supplement/fixed.pdf#page=6).

## Replaying selected claims

Run from the root of the extracted first-report package. Python 3.10 or later suffices for the first three checks. The last three require the [pinned Lean tools and prebuilt Mathlib](../PROOF.md). Set BIN to the directory containing the lean, leanexport and lean4lean executables, and PKGS to the directory **containing** the mathlib checkout and its dependencies. Replace the paths below with actual paths.

```
python -B verify.py --sources-only
python -B questions/guide.py --check
python -B check_questions.py --scope answers --plan
python -B check_questions.py --scope definitions --bin BIN --packages PKGS
python -B check_questions.py --scope obstruction --bin BIN --packages PKGS
python -B check_questions.py --scope answers --negative --bin BIN --packages PKGS
```

Each row is cumulative except for the original 420 declarations requested only in the final row. Module counts omit the generated entry point. Each source layout is checked in a fresh temporary directory.

| Scope | What to inspect | Compact | Split | Requested theorems |
| --- | --- | ---: | ---: | ---: |
| definitions | Both problem statements, equivalence and boundary cases | 4 | 4 | 9 |
| obstruction | The integer inclusion at thirteen fails to be injective, via the commutator alone | 7 | 38 | 13 |
| answers | Both questions and maps, three coefficient choices | 28 | 100 | 32 |
| star | Eight slides, contraction and lower bound | 30 | 107 | 38 |
| starts | Fixed boards and quantitative separation | 37 | 182 | 53 |
| all | All preceding targets plus the 420 original targets | 37 | 182 | 473 |

```
python -B check_questions.py --scope all --negative --bin BIN --packages PKGS --save-export compact.jsonl
python -B check_questions.py --scope all --negative --bin BIN --packages PKGS --split --save-export split.jsonl
python -B check_questions.py --scope all --compare compact.jsonl split.jsonl
```

The export files must be new. Omit the export option to have them removed with the temporary build. The option `--lean-only` explicitly skips export and the second kernel. The checker guards against duplicate module names and circular imports. With `--negative`, the original statements must pass first. The same proof term is then tried at eight altered types, including strict separation, repeated points, degree two and reversed polarity. Each must fail at the intended line with a type mismatch. This tests the sensitivity of the statements. It does not disprove the eight altered propositions.

The two kernels check formal deductions. The correspondence between the slide and these definitions is a mathematical judgement a reader can audit. The interactive examples are illustrations. No proof uses the browser.
