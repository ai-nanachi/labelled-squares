# Reading and verifying the mathematical claims

The proof sources and the auxiliary
checks accompany [the paper](paper/squares.pdf) and [its supplement](supplement/fixed.pdf). No external service
is needed for the auxiliary tests. The formal verification requires the
specific dependencies described in [the setup guide](TOOLCHAIN.md).

## Start with the definitions

[OpenSquares](questions/OpenSquares.lean) makes the tiles actual open subsets of the plane. [The reading guide](questions/README.md) connects this statement to the original presentation and gives the small checks you can run before a full build. The grid metric has its own [statement](questions/PrescribedStart.lean#L144-L152). The two homology questions do not require centres to lie on grid sites.

## What is being measured?

The space records **labelled** placements of disjoint open unit squares
in a closed four-by-four box. Sides remain parallel to the coordinate axes.
Boundary contacts are allowed. The map sends each square to its centre,
with the same label, in the ordered configuration space of distinct points
of the entire plane. First homology means singular homology. Integer
coefficients are used unless another abelian group is specified.

## Questions for a reader

| Check | Where to start | What to verify |
| --- | --- | --- |
| Direct statement | [OpenSquares](questions/OpenSquares.lean), [Readback](questions/Readback.lean) | The group comparison is literal, with a separate statement about the induced map |
| Exact spaces | [Thirteen](src/Thirteen.lean), [SquareGrid](src/SquareGrid.lean) | Open versus closed boundaries, labels, and the formula adding one half to each coordinate |
| Eight slides | [StarWord](src/StarWord.lean), [StarClass](src/StarClass.lean) | The same word returns all labels, has nonzero integral class, and contracts upon taking centres |
| Minimality | [LeastSlides](src/LeastSlides.lean), [UnitColumns](src/UnitColumns.lean) | The bound applies to all initial ordered boards. An individual square moves by one grid edge per step |
| Classification | [CentreTheorem](src/CentreTheorem.lean) | The actual induced map is computed. Its kernel has one element at twelve labels and two at thirteen |
| Discrete reduction | [COMPARISON](COMPARISON.md) | Which relations give actual singular boundaries, and how the inverse is defined on arbitrary singular chains |
| 9-tile order bound | [SignedChain](src/SignedChain.lean), [StripIndex](src/StripIndex.lean) | The central involution is central in the generated subgroup. The separate spectator calculation does not assume the corner square trivial |
| Completeness in the plane | [WINDING](WINDING.md) | The upper bound on the point-space first homology is proved, including ties and inversions |
| Coefficients | [COEFFICIENTS](COEFFICIENTS.md), [AllCentres](src/AllCentres.lean) | Relabelling, the class with coefficient a, the quotient G/2G and the field dimensions |
| Shape at length eight | [OptimalShapes](src/OptimalShapes.lean), [shortest.py](proofs/shortest.py) | Starting time and orientation both count. Relabelling does not multiply the reported number of words |
| Fixed boards | [ClosedForm](src/ClosedForm.lean), [DistanceTheorem](src/DistanceTheorem.lean) | The minimum is for any given ordered grid board. The exceptional sixteen starts have cost 3 but only require twelve slides |
| Solver | [OneSite](src/OneSite.lean), [explorer](docs/index.html) | The *same* word achieves the minimum and projects to a linearly contractible point loop at the stated base point. Maximum displacement is measured separately for each square |

## Two checks with different dependencies

From the root of the unpacked archive, with Python 3.10 or later, run

    python -B verify.py --sources-only
    python -B check_tables.py

The first checks file digests and reconstructs the compact modules from
the split sources. The second runs the original table calculations, an
independent signed presentation and an independent subgroup-index bound,
the eight-step representative and the count at length eight,
all 560 solutions, two independent searches for shorter loops,
reconstruction of the nine lower-bound tables, and tests with damaged inputs. Details are in [FORMAT](proofs/FORMAT.md).
For the proof of the lower bound itself, see Proposition 5 and the Lean
theorem in LeastSlides. The enumeration at length eight uses this lower bound.

For Lean use the full command in [the Lean guide](PROOF.md). The default compact
mode elaborates 25 files. Split mode elaborates 170. The build uses an
empty directory. The ordinary Lean elaborator, the export audit and
the second kernel are distinct steps. Logs from a particular computer
are evidence about that run. Timings depend on the machine and load.

## Scope of the formal check

The main integral results, the results for all abelian coefficient
groups, the point contraction, the order of the obstruction and the
minimum lengths are checked in Lean. The manuscript gives a real
Clifford argument. The formal sign calculation instead works over the
field of three elements. The formal upper bound on the nine-tile
strip uses the 626 two-parent deductions. The index calculation in
Appendix A is a separate Python check of the same upper bound.
Theorem 1 in the paper and Theorem 7 proved in the supplement have separate entry points. The classification
of the eight-slide words is used in the fixed-board calculation.
The calculation of the two homology groups precedes it. No result about the order of an element of the fundamental group
is inferred from its order in homology.

## Exploring the solutions

Open [docs/index.html](docs/index.html) in a recent browser. Select English at
the top, then exchange a vacant and an occupied site. The words are
embedded directly in the file. The controls set the phase of the slide
loop and the fraction of the return to the initial point configuration.
The path is drawn with equal time per slide. This changes only the clock
in the Lean concatenation. All checks work offline. The display code is
separate from the mathematical proof.

## Typesetting

The [main source](paper/squares.tex), [supplement](supplement/fixed.tex)
and vector figures are included. Compile each TeX file from its own
directory. Both sources identify the author. To include a
correspondence address, put a short inline LaTeX fragment in a local
file named `contact.tex` beside the main source. The distributed main PDF
contains the address. The optional local fragment is not distributed.
The main paper and supplement use pdfLaTeX. Run it three times on
each source to resolve references. The optional correspondence line
and compilation metadata can change the PDF bytes. For the reference
layout, insert the address on the first page in place of the ellipsis
in both positions in this line of contact.tex in the paper directory.

    {\small\href{mailto:...}{\texttt{...}}}

The supplement has no address. The optional Tectonic font mapping tool
is retained for earlier editions.
To regenerate the figures use [figures.py](paper/figures.py) with
ReportLab, including its bundled Vera fonts. No typesetting tools
or third-party Python packages are needed to check the mathematical data.


## Matching the strip calculation to the page

[Inspect line 17](questions/strip.html) or [select any row](questions/strip.md). The 26 rows in Table 1 have four placements in `Flat.di0` through `Flat.di3`. Of the 16 end commutations, four use a different set of spectators in `Flat.twoHalves`. The original and substituted boards give the same rank pairs and gap numbers by Lemma 8. The three relations in `Flat.bridges` complete the check. The command `python -I -B questions/strip_table.py` recomputes these matches from the TeX and Lean files.
