# What can be done with *every* shortest word?

[日本語](README.ja.md) · [The original questions](../en.md) · [The threshold paper A2](../../papers/A2/sharp.pdf) · [The classification paper A3](../../papers/A3/twelve-patterns.pdf) · [Try the atlas](../../papers/A3/shortest.html)

For thirteen labelled squares there is a unique nonzero integral first homology class that disappears on passing to the centres. Fix an initial placement. A word slides one tile at a time to a vacant adjacent site. We seek a word returning every label to its starting site and representing this class. Shortest always means shortest among such words at the chosen start.

**Every shortest word has the same two sharp thresholds for a free contraction.** Replace the unit squares by squares of side $s$ and follow the original centre loop. Can that particular loop be contracted to a point? The answer includes equality at the threshold. Throughout a free contraction the base point of the loop is allowed to move. A disk filling also gives a contraction fixing the starting point. Contract the domain disk linearly to that boundary point and compose with the filling. Requiring straight trajectories is a stronger condition.

| Allowed centre region | Width | A free contraction exists precisely for |
| --- | ---: | ---: |
| The original centre box | $3$ | $0<s\leq3/4$ |
| All centres for which the smaller squares fit in the box | $4-s$ | $0<s\leq4/5$ |

The general criterion is that the width must be at least $4s$. In the second row, for example, solving $4s\leq4-s$ gives $s\leq4/5$. The mathematical work is to prove the criterion for the given word. See [A3](../../papers/A3/twelve-patterns.pdf).

## What changes if each centre returns along a straight line?

At each time in the loop, interpolate all centres simultaneously back to their initial positions. This particular rule can bring two centres to the same point. To see it, number the sites in rows from the upper left, label each tile by its home site, and start with holes $0,1,4$. Here is word 1 in the atlas.

~~~text
Initial            After slide 6
 ·  ·  2  3        2  ·  ·  3
 ·  5  6  7        6  5  ·  7
 8  9  a  b        8  9  a  b
 c  d  e  f        c  d  e  f
~~~

Tile 5 is back at site 5. Tile 6 has reached site 4. The segment from site 4 back to site 6 runs through site 5 halfway along. The centre collision rules out this interpolation for every positive side. The free contraction in the table still works at the stated endpoints.

In the [atlas](../../papers/A3/shortest.html), site names are in hexadecimal. Select **02c** for vacancies $0,2,12$. Compare words 17 and 33. They differ only by interchanging slides 7 and 8, namely $2\to1$ and $5\to4$. These use disjoint sites, so the words have the same type. Their exact straight margins are $0$ and $1/3$ respectively.

The [five-example check](five_examples.py) uses rational arithmetic. For a pair of tiles let $a$ be their initial centre difference and let $b,c$ be the differences just before and after one slide. At slide fraction $t$ and return fraction $u$ the difference is

$$u a + (1-u)((1-t)b+tc).$$

The image is the entire triangle with vertices $a,b,c$, possibly degenerate. If the origin is in its interior the minimum distance is zero. Otherwise a minimum is attained on an edge. On each edge the maximum norm is the maximum of four affine functions. It suffices to check endpoints and crossings of these functions. The script checks legality, labelled return and the straight margin for the displayed words. Shortestness and the homology class come from A3.

## Read the quantifiers in Lean

The short file [StatedThresholds.lean](StatedThresholds.lean) derives five corollaries using the original A2 and A3 definitions.

1. [Wanted and Shortest](StatedThresholds.lean#L26-L35) compare the length with every labelled return at that start whose integral homology class is nonzero and maps to zero. `direct_minimum` proves equivalence to the predicate used in the census.
2. In [each_shortest](StatedThresholds.lean#L50-L58) a shortest word has already been given. Both threshold statements refer to that same word.
3. In [choose_first](StatedThresholds.lean#L62-L74) fix the start, a required straight margin $q$ and a length $n$. On the left, $\exists w$ precedes $\forall a$. One can choose a word before specifying the allowed centre window. The two parameters $q$ and $s$ have different roles.
4. [unique_pattern and word_counts](StatedThresholds.lean#L77-L88) distinguish a quotient of words from the count before taking the quotient. The twelve types allow interchanges of disjoint slides, cyclic shifts, insertion or removal of returning stems, reversal and symmetries of the entire board. The number twelve does not count homotopy classes.

### A numerical cross-check

Count shortest directed words separately for each vacancy triple, using home sites as tile names. Direction and time origin matter. The first three data columns are **exact** straight margins.

| Slides | 0 | 1/3 | 1/2 | Words | Starts |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 0 | 0 | 128 | 128 | 40 |
| 10 | 0 | 1,600 | 3,744 | 5,344 | 144 |
| 12 | 48 | 43,792 | 51,008 | 94,848 | 216 |
| 14 | 368 | 393,472 | 344,112 | 737,952 | 116 |
| 16 | 16,832 | 2,200,128 | 1,552,016 | 3,768,976 | 40 |
| 18 | 29,600 | 5,448,000 | 3,266,336 | 8,743,936 | 4 |
| Total | 46,848 | 8,086,992 | 5,217,344 | 13,351,184 | 560 |

The [A1b supplement](../../papers/A1b/fixed.pdf) chooses one word at each of 560 starts. It gets $1/2$ at 468 starts and $1/3$ at 92. At 84 of those 92 starts another shortest word achieves $1/2$. At the remaining eight the optimum at length twelve is $1/3$ and reaching $1/2$ requires fourteen slides. These 560 selected examples and the full census above have different denominators.

## Reproduce the checks

For the five examples, run `python -I -B five_examples.py` with Python 3.10 or later in this directory.

The full proof sources are in `packages/twelve-patterns.zip` inside `hard-squares-proofs-2026.zip`. In that archive read `src/Witness.lean` for legal moves, `extension/Clearance.lean` for straight margins, `window/SweepHomotopy.lean` for free contraction and `formal/Surgery.lean` for the word relation. See `formal/EveryShortest.lean`, `window/SameWord.lean`, `formal/TwelveTypes.lean` and `formal/RatesByLength.lean` for the results. In `formal/AllClasses.lean` the counts are cumulative lower bounds on the margin. Subtracting consecutive columns gives the exact buckets.

Use a fresh directory for `BUILD`. Run these commands from the directory containing this guide, replacing the capitalized paths by the extracted proof directory, a new build directory, the pinned binary directory and the built Mathlib packages directory. The A3 README specifies the dependencies. The first command builds and verifies A3 and can take several hours.

~~~sh
python -B A3/verify.py --keep-build BUILD --bin BIN --packages PACKAGES
python -I -B verify_statements.py --a3 A3 --built BUILD --bin BIN --packages PACKAGES
~~~

The [second command](verify_statements.py) checks the A3 sources against the saved build, compiles the five corollaries, checks their axioms and replays their dependency closure with Lean4Lean. Use `--lean-only` on this second command to stop after the first kernel. Keep control of the local build directory. Byte comparisons of the sources alone do not establish the provenance of compiled objects. These five reading aids are recorded separately from the 628 original A3 targets and from the 473 targets of the first report.
