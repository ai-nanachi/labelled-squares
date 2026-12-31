# Why the actual centre map has the displayed normal form

Let \(Y_n\) be the space of injective maps from \(\{1,\ldots,n\}\)
to \(\mathbb C\). The proof has a lower bound and an upper bound of quite
different kinds. Their common number is \(\binom n2\).

## 1. Readings on singular chains

For labels \(i\ne j\), apply the argument map to \(z_i-z_j\) along a
singular arc. Lift the circle-valued argument to a continuous real path
starting at a fixed choice of argument of the initial value. Subtract the
fixed argument at the terminal value. The result is an integer multiple
of \(2\pi\). Its integer coefficient is the reading of the arc.

Additivity under concatenation follows by translating the second lift.
On the three faces of a singular triangle the sum with boundary signs is
zero. Indeed the broken path and the diagonal in the parameter triangle
are homotopic with fixed ends. The argument map remains defined during
this homotopy since the original simplex takes values in \(Y_n\).
This proves that the reading passes to one-chains modulo boundaries and
then to \(H_1\). Changing the endpoint choices adds a coboundary.

The map on labelled square classes followed by all these readings is
computed using actual polygonal slides. The continuous lift along the
difference of two centres gives the signed ray count of the finite
calculation. Every square class has a representative at a fixed labelled
base board by the singular comparison. On those representatives the
finite inverse realizes every tuple of integers. Thus the reading map
on \(H_1(Y_n)\) is surjective for each of the two values of \(n\).
For thirteen labels both choices of the additional bit have the same
tuple. See [PlaneAngles](src/PlaneAngles.lean),
[ProjectLoop](src/ProjectLoop.lean) and [Recover](src/Recover.lean).

## 2. An upper bound that includes possible torsion

Work in \(D=C_1(Y_n;\mathbb Z)/\partial C_2(Y_n;\mathbb Z)\).
Elements of \(D\) need not be cycles. For a legal straight segment from
\(p\) to \(q\), write \(E(p,q)\) for its class in \(D\).
Coning an arc from a fixed apex gives a continuous parameter square.
Cutting it into two triangles gives the perimeter identity
\[
 E(p,\gamma(1))=E(p,\gamma(0))+[\gamma].
\]
This applies whenever all the segments from \(p\) to the arc are legal.
In particular a legal filled triangle has zero boundary in \(D\).

Use the base configuration \(B_k=\mathrm i k\). For each pair \(i<j\)
of labels use four convex conditions, any one of which excludes collision.

* The real part of point \(i\) is smaller than that of \(j\), with ties
  allowed when the imaginary part of \(i\) is strictly smaller.
* The reverse real order holds, with **the same** tie convention.
* The imaginary part of \(i\) is strictly smaller than that of \(j\).
* The imaginary part of \(j\) is strictly smaller than that of \(i\).

The weak sectors need only be convex. A separate, open neighbourhood
argument below uses strict inequalities. Choosing a common sector for
each pair at the three corners suffices to fill the triangle.
See [Sectors](src/Sectors.lean) and [PlaneFan](src/PlaneFan.lean).

### One generator for each unordered pair

Call a configuration regular if its real coordinates are distinct.
For regular endpoints in a common strict sector for every pair, set
\[
 D(p,q)=E(B,p)+E(p,q)-E(B,q).
\]
Here \(D(p,q)\) denotes a cycle in the group \(D\). It is zero if no
horizontal order changes. Suppose only the order of \(i<j\) changes,
from increasing to decreasing. If both endpoints have increasing heights
at \(i,j\), coning to \(B\) again gives zero. In the other case both
have decreasing heights. The cycle then equals a fixed triangle class
\(m_{ij}\), independent of the positions of the other labels.

To see this, change heights at both endpoints to \(1,0\) at \(i,j\)
and to \(3+k\) for each other label \(k\). The two real orders are
unchanged and the distinguished heights stay decreasing, so the change
is supplied by filled triangles. Choose an intermediate real configuration
where the two distinguished abscissae agree, and use heights \(0,1\)
at that pair and \(3+k\) elsewhere. This is a new apex. The two triangles
from \(B\) to this apex and one endpoint are legal by the tie convention.
Finally change all other real coordinates to zero. Make the apex and
endpoint abscissae at the distinguished pair \((0,0),(0,1),(1,0)\).
Each of the three sides sweeps a quadrilateral made of two legal
triangles. The distinguished pair uses the appropriate weak horizontal
sector or a strict vertical sector, and all other pairs have strictly
ordered heights. Cancelling the sides proves the assertion. Reversing
the crossing changes its sign. See [Meridian](src/Meridian.lean)
and [SingleCrossing](src/SingleCrossing.lean).

### Simultaneous crossings and arbitrary continuous arcs

Among all inverted pairs choose one with the smallest initial horizontal
gap. No third abscissa can lie between them, since the final ordering
would force a smaller inverted pair. Interchange just their abscissae.
All other orders are preserved. For the chosen pair both endpoints
share a strict vertical comparison. The three configurations before,
after and at the final endpoint form a legal filled triangle. The number
of inversions has decreased, so induction shows
\(D(p,q)=0\bmod \langle m_{ij}\rangle\).
This procedure needs no transversality assumption. See
[Flip](src/Flip.lean) and [Sweep](src/Sweep.lean).

For a possibly nonregular \(p\) replace its real coordinates by the ranks
of the lexicographically ordered pairs (real coordinate, label).
Call this regular configuration \(p^*\). Every previous strict horizontal
or vertical comparison is preserved. There is no requirement that the
operation \(p\mapsto p^*\) be continuous. Define
\[
 L(p)=E(B,p^*)+E(p^*,p).
\]
On an arc contained in a neighbourhood preserving all strict comparisons
of one configuration, use the cone from its resolved initial point and
the triangle at the terminal point. The preceding induction gives
\[
 [\gamma]=L(\gamma(1))-L(\gamma(0)) \pmod{\langle m_{ij}\rangle}.
\]
Each frame has such an open neighbourhood since there are finitely
many comparisons. Compactness of the parameter interval gives a dyadic
subdivision on which the local formula applies. Splitting an arc into
two halves is equality modulo a singular triangle boundary, so endpoint
terms telescope. See [ResolveTies](src/ResolveTies.lean) and
[LocalPrimitive](src/LocalPrimitive.lean).

On the whole singular chain complex the last equation factors the
quotient map through the degree-one boundary. Hence the image of
\(H_1(Y_n;\mathbb Z)\hookrightarrow D\) is contained in the subgroup
spanned by the meridians. This works for arbitrary singular cycles
without expressing them as a sum of based loops. See
[MeridianSpan](src/MeridianSpan.lean).

## 3. Two bounds determine the map

Write \(V:\mathbb Z^{\binom n2}\to D\) for the map with columns the
meridians. The tuple of readings \(W:D\to\mathbb Z^{\binom n2}\)
is defined on all of \(D\). Its restriction to homology is surjective
by Step 1. This homology lies in the image of \(V\) by Step 2. Therefore
\(WV\) is a surjective endomorphism of a finite free abelian group and
is injective by Noetherianity. It follows that \(W\) is injective on
the image of \(V\), hence on homology. This argument controls integral
torsion and index simultaneously. No determinant, division by a
candidate index, or count of rational dimensions is required.

[MeridianBound](src/MeridianBound.lean) gives this argument,
[WindingBasis](src/WindingBasis.lean) applies it to the two spaces and
[CentreTheorem](src/CentreTheorem.lean) states the result directly for
the actual continuous map on singular homology.
