# Ternary cube templates for the even interpolation in a five-term progression

For a ternary word \(a\in\{0,1,2\}^D\) let \(Q_a\) be the open cube
of side \(1/3-2\epsilon\) centred at \((a+1/2)/3\) in the torus.
Assume \(0\le\epsilon<1/18\). Let \(S\) be a set of words and let
\(f:\bigcup_{a\in S}Q_a\to\mathbb R^s\) be a measurable map. Suppose
every modular five-term progression in its domain satisfies
\[
 f(x_0)-2f(x_2)+f(x_4)=0.
\]
Then on each cube \(f\) is affine with the same linear part \(M\).
Writing \(r=\operatorname{rank}M\), the number of words satisfies
\[
             |S|\le 3^{D-r}2^r .
\]
In particular the measure is at most \((2/3)^r(1-6\epsilon)^D\).
This counts the number of slope dimensions actually controlled.
Taking all cubes with the first \(r\) digits in \(\{0,1\}\) attains
the counting bound, with \(f(x)=(x_1,\ldots,x_r)\) in the usual
representatives. The mask can contain ternary cap sets with more than
\(2^D\) words only by giving up rank or the full even identity.

## Proof

Within each individual cube, insert the two intermediate quarter-points
of any segment. The five-term identity becomes the midpoint equation,
so the standard measurable Jensen theorem on open convex sets gives
an affine map on the cube. Write it as
\[
 f(x)=M_a(x-u_a)+y_a,\qquad u_a=(a+1/2)/3 .
\]
Here the local displacement from centre always lies in the ordinary
centred cube. To compare any two different words \(a,b\in S\), let
\(e\in\{-1,0,1\}^D\) be the coordinatewise shortest signed displacement
of their digit centres, so \(e=b-a\pmod3\). Work in the Euclidean lifts
where the centres are \(u_a\) and \(u_a+e/3\). In every differing
coordinate put the five samples at displacements
\((i-5/2)h e_j\), \(0\le i\le4\), from the common untrimmed cell wall,
with \(h=1/9\). In coordinates with \(e_j=0\), keep all samples at
their common centre. The first three samples lie strictly inside the
lift of \(Q_a\) and the final two strictly inside the lift of \(Q_b\).
Indeed their distance to the shared wall is at least \(1/18\) and
at most \(5/18\), leaving a margin at either end after trimming.
The whole five-term progression may now be translated by any vector
in a neighbourhood of zero without changing any membership.

On the first three samples evaluate the known affine formula for
\(Q_a\). The midpoint equation forces the continuation of this
formula to give \(f\) at the last sample in \(Q_b\). Varying the
translation shows that the two lifted affine maps agree on an open
set. Thus \(M_a=M_b=M\) and
\[
                    y_b-y_a=M e/3 .
\]
This identity holds for every pair of retained words, even when their
untrimmed cubes meet only at a vertex.

Choose a set \(J\) of \(r\) linearly independent columns of \(M\).
Fix the other \(D-r\) digits and consider the words of \(S\) in this
slice. If the projection to any digit in \(J\) contains all three
values, choose three words with that successive digit \(0,1,2\).
The three shortest signed displacements around the resulting triangle
sum to a vector \(h\) supported on \(J\), with entry \(3\) in the
chosen digit. Summing the three centre identities gives \(Mh=0\),
which contradicts linear independence. Thus each of the \(r\) digits
has at most two values on each slice, proving the bound.

This rules out a particular attempt to use the nine-point ternary cap
\(z=x^2+y^2\) in three dimensions, compared with eight Cartesian
words. The result permits arbitrarily mixed and initially unrelated
measurable Euclidean charts. It requires the even identity for every
retained five-term progression. An additional gate admitting a small
exceptional family of progressions is outside this hypothesis.
