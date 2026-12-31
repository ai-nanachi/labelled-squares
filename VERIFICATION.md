# Verification and scope

[Formal coverage](SCOPE.md) · [Pinned tools](first-report/TOOLCHAIN.md) · [Contents](CONTENTS.md) · [Edition](EDITION.md)

## Where to start

1. [A1. Does the statement match the question?](first-report/questions/README.md) Start with [the open subsets](first-report/questions/OpenSquares.lean), [the proof of equivalence](first-report/questions/Touching.lean) and [the answers](first-report/questions/GeometricAnswers.lean). The [printable guide](first-report/questions/question-en.pdf) reprints the exact source lines. For the hand argument compare [Table 1](first-report/questions/strip.html) and [the corresponding Lean lines](first-report/questions/strip.md) · [日本語](first-report/questions/strip.html?lang=ja).
2. [A1. Theorem statements in Lean](first-report/src/CentreTheorem.lean), especially `positive_twelve`, `exact_thirteen` and `centre_classification`. For the shortest loop see [StarClass.lean](first-report/src/StarClass.lean). The [guide](first-report/PROOF.md) identifies the spaces, coefficients, actual maps, tools and dependency versions.
3. [A1. Assumptions, checks and limitations](first-report/CHECKS.md). The compact and split presentations are two arrangements of the same argument. Each has 473 target declarations, including the original 420. The number of declarations checked in their transitive dependencies differs.
4. [The standalone papers](CONTENTS.md) give mathematical arguments and the scope of the checks. The archives for A2 and A3 contain extensions of earlier inputs. For A3 the full entry is `verify.py`. Its predecessor `verify_all.py` covers the threshold extension only.
5. [Current kernel checks](kernel-checks.csv) include an archive hash and a separate fingerprint of the exported declarations. Rows can overlap. The 48 replay configurations include two layouts for A1 and its supplement and separate runs for F1 and F2. The three reading notes below have their own [execution records](answers/CHECKS.md).
6. [A2 and A3. How to read the quantifiers](answers/geometry/README.md) · [日本語](answers/geometry/README.ja.md). A [short Lean file](answers/geometry/StatedThresholds.lean) gives five corollaries of A3. The [five example words](answers/geometry/five_examples.py) can be checked with rational arithmetic. Both aids accompany the reader bundle. Their checks are reported separately from the 48 archive replays.
7. [A1 and F4. Which direction is refuted?](answers/vacancies/README.md) · [日本語](answers/vacancies/README.ja.md). The argument for twelve squares contradicts the **necessary** direction of the biconditional. [PrintedAnswer.lean](answers/vacancies/PrintedAnswer.lean#L15-L35) uses the original coordinate convention. The general **sufficient** direction has a proposed argument in F4, under the two integral assumptions stated there. Its general topology remains outside the Lean files.
8. [A1. Isomorphic groups with a noninjective centre map](answers/coefficients/README.md) · [日本語](answers/coefficients/README.ja.md). The [three-page note](answers/coefficients/coefficient-note.pdf) and [formal statements](answers/coefficients/WhichCoefficients.lean#L46-L76) characterize the answer for arbitrary abelian coefficient groups. Ten statements include the algebraic argument and its application. Four more treat binary sequences explicitly.

All 48 configurations passed export and second-kernel checks. The logs in the verification archive identify each run. These counts include shared declarations.

A pass for a declared Lean statement applies to its stated objects, hypotheses and axioms. The relationship of geometric constructions to definitions, arguments given in prose, and imported results still warrant review. For example, a finite calculation about one representation cannot by itself validate the identification of the topological space. See the local guides for the role of each verification. Do not add counts of targets or declarations to obtain a count of theorems.

## Local checks for the first report

From the extracted repository, with Python 3.10 or newer, run

```text
cd first-report
python -B verify.py --sources-only
python -B check_tables.py
```

For Lean and Lean4Lean use the toolchain and prebuilt dependencies from [the setup guide](first-report/TOOLCHAIN.md).

```text
python -B check_questions.py --scope all --negative --bin /path/to/lean/bin --packages /path/to/.lake/packages
```

## File integrity

With Python 3.10 or later, first compare the outer ZIP digest to the one supplied with the distribution. The following command reads the archive without extracting or executing its contents.

```text
python -I -B check_collection.py hard-squares-proofs-2026.zip
```

Alternatively, from the unmodified, extracted verification folder use `python -I -B check_collection.py .`. The checker tests the file inventory, per-paper TeX fingerprints and correspondence of the PDFs to the catalogue. These comparisons can detect corruption. They do not by themselves establish provenance or mathematical validity.

## Reading the records

The [catalogue](catalogue.json) gives the page range, PDF digest and `tex_main` of each paper. `tex_tree_sha256` hashes a UTF-8 list of the package's TeX paths in case-sensitive order, including any shared inputs. Each line is the lowercase SHA-256, two spaces, the path with forward slashes and a line feed. The optional `contact.tex` for A1 is documented in `first-report/REVIEW.md`. It reproduces the address printed on the first page. Omit it to produce the contact-free layout.

The [kernel ledger](kernel-checks.csv) distinguishes the published files from the inputs of the reference runs. For A1 and its supplement the input was a source tree. Other runs used the ZIP identified by `replay_zip_sha256`. The verification archive contains target lists in `targets/`, transcripts in `logs/` and source digests in `inputs/` (published) and `reference-inputs/` (checked). The only changes to Lean inputs are to a credit line in an ordinary comment in SquareGrid and its combined copy. The checker verifies both sets of digests by reversing that exact substitution. No theorem, proof, or verification program used by those runs changed. The export digest identifies the LeanExport stream. The [reproduction table](replay.json) distinguishes the current packages from those used for numerical checks.

A1 and A1b share one archive and one list of statements in two layouts. F1 and F2 share an archive but have separate checks. The result is 46 archives for 48 papers and 48 configurations. Repeated uses of one declaration are not separate proofs. Statements in the coefficient, geometry and vacancy notes have their own counts.

## Find a declaration

[Open the Lean index](answers/lean/index.html?lang=en) · [日本語](answers/lean/index.html?lang=ja). The 4,695 appearances cover 3,256 distinct names in 431 source texts. Selecting a name shows the statement, surrounding source, run, package location and digests. For A1 and A1b both layouts point back to the individual source files. Check the hypotheses and definitions before interpreting a declaration.

## How to read the evidence

**A1 and A1b.** The two builds expose the same 473 statements. The group comparisons `Q12` and `Q13` are different questions from the properties of `onH₁`. The latter refers to the homomorphism induced by taking centres. The term `SF` in `LabelledSquare` uses lower corners. In `FourByFourQuestion` it uses centres. The homeomorphism `translate` in `questions/Coordinates.lean` changes coordinates. The checker examines the declarations in the source and their dependencies. It cannot choose the right formulation for the reader.

**A2 and A3.** In `labelled-squares-thresholds.zip` read `words.json` for 560 initial words, 84 alternative words and eight detours. The section 7 sign check applies to these 652 words. In `twelve-patterns.zip` read `census/checks/atlas.json` for 743 pairs of half paths indexed by 77 representative vacancy sets. The nine starting sets in Section 2 account for 245 of these pairs. To check the counts separately, run `python -I -B verify_atlas.py packages` from the root of the extracted verification archive. The 3,836 classes of the paper, the 13,351,184 directed words and the twelve types must be read with their respective equivalences. Interpolating each centre along a straight line is more restrictive than allowing a general contraction. A disk filling also supplies a based contraction.

**C.** Use C4 for the ranks. Its numerical conclusion is separate from the hypotheses of C6 on the centre map and top cells. In C5, 13-primary refers to a prime and the board has twelve tiles. Other primes remain open. The four earlier papers in the historical folder of the verification archive are references for earlier arguments. The copy of A1 marked `first-r1.2.pdf` within C1 is also historical. Cite revision 1.5.

**F.** F1–F4 take the integral versions of Theorems 1.3 and 1.5 of [González, Kahle and Wawrykow, version 1](https://arxiv.org/abs/2602.21300v1) as inputs. Their full comparison statements are conditional. F2 treats the maps into total degree two and the order on intersections separately. F4 also assumes both sides are at least k + 2. The one-fewer-vacancy examples of F5 do not depend on these hypotheses for their proof of failure. Sufficiency remains a separate part of the sharpness assertion. F6 asks for surjectivity. The wording of the converse question is that of Conjecture 6.2 of [the preprint](https://arxiv.org/abs/2207.13139).

## Important distinctions
- D4 describes an integral image and its saturation. It does not assert that the same torsion occurs in the source. D6 separates the subgroup generated by specific motions from the full image. D7 gives tests on actual cycles. Its twelve candidate groups are possibilities for the part at three.
- D8 is a test for the whole 2-part. D9 concerns transfers from three-colour quotients. D10 classifies an algebraic interval of invariant subgroups, leaving the actual image open. D11 is sharp under a universal norm requirement.
- D12 supplies a two-sheet integral cycle. Both the symbolic and the direct numerical replay give 72 as a sufficient multiplier. The 17 Lean targets include the parity decomposition, the wall test, the abstract flag-combination step and arithmetic. The cubical and angular arguments are in the paper. The reduced list uses the full D10 table.
- D13 proves a cost bound on direct transfers and gives a parity test. Its finite checks include the orbit tables and both norms. The 22 Lean targets include the four-sheet integrality criterion. D14 meets the criterion on the board.
- D14 attains 36. Its full replay requires a C++20 compiler with a GNU-compatible command line. This step took about 25 minutes in a low-priority run. Timing depends on the system. The eight-bit example alone is insufficient. The second replay checks the physical sheets modulo 64. The 22 Lean targets include exactness from the final carries.
- D15 identifies the first possible symmetry quotient for a factor of 12 by direct transfer. The 32 Lean targets include the integral invariant representative lemma on a graph, the fixed-name calculation modulo three and the reading criterion. The group arguments use D13 and the paper proof. The example that passes the test is in the larger space of points.
- G4 computes the first kernel when alignments are forbidden. Its 45 Lean targets cover steps on reversal, two-periodic complexes, the induction, angular comparison and a path minor. The geometry and the comparison of the connecting maps on the word complex are in the written argument. The finite checks compare signed incidence and angular matrices through seven labels and real-order minors through eight.
- G5 gives the power-of-two criterion for unordered points. Its 49 Lean targets include binary uniqueness, the detecting Bockstein term, extension maps and integral coordinates for both nonsplit presentations. Geometry and the topological identifications are proved in the text. The scripts check 435 cases of the first comparison and integer column matrices through 14 points.
- G6 computes the integral comparison when a long line is unique. Its 70 Lean targets include prime blocks, chain homotopies, the projection, swap records and signed diagonal quotients. The point-space input and geometric calculations require review of the written proof. The scripts check direct projections in 298 small degree groups and both large examples.

## Reproduction by package

In the verification archive, open `packages/` and extract the indicated ZIP to its own empty directory. The working directory in the third column is relative to that directory. A dot means its root. Run each entry in the last column after `python -B` with assertions enabled. Some require additional tools, including a C++20 compiler for the D14 calculation. Check the local README for dependencies and larger options.

These commands are selected checks. Some take matrices, certificates or ranks as input. In particular, the C4 totals and the modular rank certificates have separate reproduction procedures. The table is not an instruction to regenerate all modular ranks. Lean builds have their own commands and their own checks of the exported declarations.

| Papers | Inside packages | Working directory | Commands after `python -B` |
|---|---|---|---|
| A1, A1b | `labelled-squares-r1.5.zip` | `labelled-squares/first-report` | `verify.py --sources-only`<br>`questions/guide.py --check`<br>`questions/strip_table.py`<br>`check_questions.py --scope all --plan`<br>`check_tables.py` |
| A2 | `labelled-squares-thresholds.zip` | `labelled-squares-thresholds` | `checks/review.py` |
| A3 | `twelve-patterns.zip` | `twelve-patterns` | `census/checks/review.py` |
| B1 | `four-vacancies.zip` | `four-vacancies` | `verify.py --python-only` |
| B2 | `three-vacancies.zip` | `three-vacancies` | `verify.py --python-only` |
| B3 | `two-rows.zip` | `two-rows` | `verify.py --python-only` |
| B4 | `five-vacancies.zip` | `five-vacancies` | `verify.py --python-only` |
| B5 | `narrow-boards.zip` | `narrow-boards` | `verify.py --python-only` |
| C1 | `labelled-higher.zip` | `labelled-higher` | `verify.py --python-only` |
| C2 | `sectors.zip` | `sectors` | `ranks.py` |
| C3 | `slim.zip` | `slim` | `verify.py` |
| C4 | `pivots.zip` | `rank-certificate` | `verify.py` |
| C5 | `diagonals.zip` | `diagonals` | `verify.py` |
| C6 | `deficit.zip` | `deficit` | `verify.py` |
| C7 | `palette.zip` | `palette` | `verify.py` |
| C8 | `turns.zip` | `turns` | `verify.py` |
| D1 | `three.zip` | `three` | `verify.py --python-only` |
| D10 | `oddcover.zip` | `oddcover` | `verify.py` |
| D11 | `norms.zip` | `norms` | `verify.py` |
| D12 | `half.zip` | `half` | `verify.py`<br>`direct.py`<br>`interval.py` |
| D13 | `fourfold-test.zip` | `fourfold-test` | `verify.py` |
| D14 | `fourfold-lift.zip` | `fourfold-lift` | `verify.py`<br>`crosscheck.py`<br>`interval.py` |
| D15 | `five-pairs.zip` | `five-pairs` | `verify.py` |
| D2 | `match.zip` | `match` | `verify.py --python-only` |
| D3 | `shadow.zip` | `shadow` | `verify.py --python-only` |
| D4 | `orbit.zip` | `orbit` | `verify.py` |
| D5 | `triangles.zip` | `triangles` | `verify.py` |
| D6 | `nested.zip` | `nested` | `verify.py` |
| D7 | `colours.zip` | `colours` | `verify.py` |
| D8 | `hurdles.zip` | `hurdles` | `verify.py` |
| D9 | `triparity.zip` | `triparity` | `verify.py` |
| E1 | `ring.zip` | `ring` | `verify.py` |
| E2 | `outer.zip` | `outer` | `verify.py --python-only` |
| E3 | `nine.zip` | `nine` | `verify.py` |
| E4 | `integral.zip` | `integral` | `verify.py` |
| F1, F2 | `stability-2-3.zip` | `.` | `twelve-vacancies/check.py --small-board`<br>`twenty-vacancies/check.py` |
| F3 | `quadratic.zip` | `quadratic` | `verify.py` |
| F4 | `sharp.zip` | `sharp` | `verify.py` |
| F5 | `threshold.zip` | `threshold` | `verify.py` |
| F6 | `rings.zip` | `rings` | `verify.py` |
| G1 | `walls.zip` | `walls` | `checks.py` |
| G2 | `lines.zip` | `lines` | `layers.py --full`<br>`mixed.py --full`<br>`rooms.py` |
| G3 | `star.zip` | `star` | `test.py --full-eight --linear-eight` |
| G4 | `first-kernel.zip` | `first-kernel` | `verify.py` |
| G5 | `unlabelled-lines.zip` | `unlabelled-lines` | `verify.py` |
| G6 | `line-sweep.zip` | `line-sweep` | `verify.py`<br>`examples.py` |
