# Which direction does the twelve-square example settle?

F4 uses the integral versions of GKW Theorems 1.3 and 1.5 as inputs. The converse here refers specifically to Conjecture 6.2 in the AKM preprint.

[日本語](README.ja.md) · [A1, Theorem 1](../../papers/A1/squares.pdf#page=1) · [F4, main theorem](../../papers/F4/sharp.pdf#page=1)

Write $v=wh-n$ and $S_k=(k+1)(k+2)$. Consider labelled open unit squares with fixed orientation in a rectangle with integer side lengths. Assume both sides are at least $k+2$. Let $I_k$ mean that **taking the centres induces an isomorphism** in singular homology in degree $k$.

| Statement | Direction | What the formal file does |
| --- | --- | --- |
| [Alpert, Kahle and MacPherson, Conjecture 6.2, p. 15](https://arxiv.org/pdf/2207.13139#page=15) | $I_k\iff v\ge S_k$ | Refutes necessity at $k=1$. |
| [González, Kahle and Wawrykow, Conjecture 1.7, p. 2](https://arxiv.org/pdf/2602.21300#page=2) | $v\ge S_k\implies I_k$ | States the assertion and shows how its universal quantifiers imply the version through degree $k$. |
| [Theorem of F4](../../papers/F4/sharp.pdf) | $v\ge S_k\implies I_i$ for $0\le i\le k$ | The general proof is in the manuscript. Its separate Lean package checks selected lemmas. |

### Check the counterexample in four lines

For $w=h=4$ and $k=1$ the side condition reads $4\ge3$. With twelve squares there are only $16-12=4$ vacancies, fewer than $S_1=6$. The first report proves that $I_1$ holds. Consequently $I_k\Rightarrow v\ge S_k$ fails in general. The same board cannot test the sufficiency implication because its hypothesis fails.

For thirteen squares there are three vacancies. With integer coefficients the comparison fails. With rational coefficients it succeeds. The conclusion at twelve squares works for **every** abelian coefficient group, so the counterexample to necessity does not depend on choosing between these conventions.

### What the sixteen Lean declarations say

Start with [the definitions](VacancyRange.lean#L24-L49), which import only Mathlib. The two ordered configuration spaces have their subspace topologies, and `Comparison` tests the specific map. The expression `Enough` uses $n+S_k\le wh$. [vacancy_count](VacancyRange.lean#L52-L57) compares it with subtraction on natural numbers.

The [quantifiers](VacancyRange.lean#L61-L74) separate the two directions. The sufficient statements order the sides as $w\ge h$ as in Conjecture 1.7. The file also spells out the capacity check for necessity. [same_sufficient_question](VacancyRange.lean#L84-L90) is an equivalence *between statements*. If the implication is proved for every degree, it applies at $i\le k$ since $S_i\le S_k$. Conversely, take $i=k$. This does not establish either implication by itself. The $6\times6$ example at the end is an arithmetic check of a case beyond the additional bound $v\ge kh+2$.

There is a half-unit coordinate shift to check. The [definition on pp. 2–3 of Alpert, Kahle and MacPherson](https://arxiv.org/pdf/2207.13139#page=3) uses $[1,p]\times[1,q]$. The first report uses $[1/2,p-1/2]\times[1/2,q-1/2]$. [ShiftedCoordinates](ShiftedCoordinates.lean#L17-L46) spells out the former inequalities, including the disjunction of the two coordinate tests. Add $(1/2,1/2)$ to **every centre and every target point**. These two homeomorphisms intertwine the inclusions. [same_question](ShiftedCoordinates.lean#L67-L77) proves that the two tests for an isomorphism agree in every degree.

Now read [the counterexample](ConverseExample.lean#L17-L40). The identification at $4\times4$ in degree one is by `Iff.rfl`. Its two sides reduce to the same proposition. [inclusion_maps](../../first-report/questions/Answers.lean) supplies the actual isomorphism. No theorem of F4 is used. [The final two statements](ConverseExample.lean#L43-L56) explain the different behaviour at thirteen.

The [last proof](PrintedAnswer.lean#L15-L34) returns to the published coordinates and the subtraction form of the vacancy inequality. The outer negation in `printed_counterexample` refutes a universal biconditional. It does not negate the sufficient direction.

The 28 targets of `sharp.zip` cover exactness of word complexes, wall estimates and elementary elimination. A review of the general topological argument in [F4](../../papers/F4/sharp.pdf) still has to check the geometric comparison, the cover and the induction on boards. The sixteen declarations here are separate from those targets and from the 473 in the first report.

### Reproduction

Use the complete reader directory. In this directory put the pinned binary and prebuilt package paths from [A1](../../first-report/PROOF.md#reproduction) in place of `BIN` and `PACKAGES`.

~~~sh
python -I -B verify_directions.py --range-only --bin BIN --packages PACKAGES
python -I -B verify_directions.py --bin BIN --packages PACKAGES
~~~

The first command checks the seven statements about the vacancy condition and the coordinate change, starting from Mathlib. The second builds all the required project modules in a new directory. It checks the sixteen statements, tests three deliberate changes of conclusion and sends the export to Lean4Lean. Add `--lean-only` to stop before export.

To keep a fresh build for another run, add `--keep BUILD` with a new directory name. In a later run `--reuse BUILD` permits reuse of previously compiled project dependencies when their sources match. The four files of this guide are always compiled anew. Reuse only a trusted build you made locally. The script requires the second kernel in this mode.
