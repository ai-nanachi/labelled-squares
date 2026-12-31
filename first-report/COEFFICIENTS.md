# The action on labels and change of coefficients

## The extra coordinate really is fixed

An action on a group isomorphic to \(\mathbb Z^{78}\oplus\mathbb Z/2\)
can permute the integer coordinates and send the last coordinate \(b\)
to \(b+u(w)\) for a homomorphism \(u\) of the integer vector \(w\).
The uniqueness of the element of order two by itself does not rule out this
term. [InvariantBit](src/InvariantBit.lean) rules it out for the splitting
used here.

A permutation acts by precomposition on the labelled coordinates.
Reindexing a motion gives the very same list of physical slides with the
initial list of sites reordered. To read the binary character at the original
base board, insert an access walk to the reordered board at the beginning
and its reverse at the end. Their contributions to the abelian singular
chain class cancel. In the word presentation the result is conjugation,
since the rank word for a physical slide is insensitive to the ordering
of the list of sites. The conjugation invariance of the finite sign
character now gives the equality of the two binary readings. The proof
uses actual legal walks from the connected labelled graph.

Pair windings are reordered by exactly the same permutation, and exchanging
the two entries of a pair leaves the winding unchanged. [LabelAction](src/LabelAction.lean)
therefore proves the assertion on all integral classes. The comparison
with general coefficients transports this equality to the last coordinate
in \(G/2G\). See [AllCentres](src/AllCentres.lean).

## A direct degree-one coefficient argument

Write \(C_j(X;G)\) for singular chains with constant coefficients in an
abelian group \(G\). For \(a\in G\), the morphism \(\mathbb Z\to G\)
sending \(1\) to \(a\) induces \(u_a\) on chains and homology.
For any fixed degree, two maps from chains agree if they agree after
every \(u_a\), by the coproduct description on simplices. The issue
is to show this for homology and to construct all induced bilinear maps.

Choose one point in each path component of \(X\), and for each \(x\)
a path from that point to \(x\). These paths define \(b:C_0\to C_1\)
for every coefficient group. Write \(d:C_1\to C_0\) for the boundary.
The ends of any singular arc have the same chosen starting point. Thus
\(dbd=d\) and \(1-bd\) projects one-chains onto cycles. These choices
commute with changing the coefficients. The resulting map
\(r_G:C_1(X;G)\to H_1(X;G)\) is the usual quotient on cycles and
vanishes on boundaries. It commutes with every \(u_a\).
[Access](src/Access.lean) and [NormalCycle](src/NormalCycle.lean) check
the identities including the endpoint signs. No connectivity hypothesis
on \(X\) is needed, and the chosen paths need not vary continuously in \(x\).

Given a biadditive \(\phi:H_1(X;\mathbb Z)\times G\to D\), assign to the
singular arc \(p\) with coefficient \(a\) the value
\(\phi(r_{\mathbb Z}(p),a)\). This kills every boundary by testing on
all integral simplices with the coefficient varied. It descends to a
homomorphism on \(H_1(X;G)\). The condition that its value on \(u_a x\)
be \(\phi(x,a)\) determines it uniquely, since \(r_G\) is onto and
commutes with \(u_a\). This proves the universal property in
[UniversalH1](src/UniversalH1.lean). The resulting equivalence
\[
 H_1(X;G)\simeq H_1(X;\mathbb Z)\otimes_{\mathbb Z}G
\]
is natural for continuous maps of spaces, even though the choices of
access paths were not made natural. Both sides of the comparison square
agree on all \(u_a x\). See [ChangeOfRing](src/ChangeOfRing.lean).

## Applying the comparison

Distribute the tensor product over the finite product of integer
coordinates. For the extra summand the map
\((\mathbb Z/2)\otimes_{\mathbb Z}G\to G/2G\) sends \(1\otimes a\)
to the coset of \(a\). Its inverse is well defined since
\(1\otimes(a+a)=0\). [BinaryFactor](src/BinaryFactor.lean) gives the
two inverse maps. [ReadScalars](src/ReadScalars.lean) assembles the
coordinate systems. The centre maps become identity and projection by
naturality. This proves the general result and both special cases.

For coefficients in which every element doubles to zero, the first
entry of the 79-entry source array is the additional coordinate. For a
field in which \(2\ne0\), every element can be divided by two and the
last factor vanishes. No assertion is made about higher homology or
the order of a path in a fundamental group.
