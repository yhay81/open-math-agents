# A coarse slope filter without seam erosion

For an integer \(d\ge1\) and \(0<w\le1\), there is a measurable
\(S\subset[0,2/3)^d\) of Haar measure
\[
 |S|\ge c(2/3)^d\frac{w}{\sqrt d}\frac{r_{5,2}(M)}M,
 \qquad M=\lceil 1+\sqrt d/w\rceil ,
\]
such that every modular five-term progression \(x_0,\ldots,x_4\) in
\(S\) satisfies \(\|x_2-x_0\|_2^2\le Cw\) in the ordinary
representatives. Here \(r_{5,2}(M)\) excludes every nonconstant
integer-valued polynomial sequence of degree at most two, including
ones with repeated entries. All constants are absolute.

## A quadratic up to the midpoint defect

Put \(H(t)=(t-1/2)_+\), \(F(x)=\sum H(x_a)\), and
\(E(x)=\sum(\{2x_a\}-1/2)^2\).
The length-\(2/3\) interval lemma makes the even triple ordinary in
each coordinate. With \(v=x_2-x_0\), set \(z_i=x_0+i v/2\).
Then \(z_i\in[0,2/3)^d\), \(\{2z_i\}=\{2x_i\}\), and \(z_i=x_i\) at
the even indices. The scalar identity
\[
 (\{2z\}-1/2)^2=(2z-1/2)^2-4H(z)
\]
gives \(E(x_i)=P(i)-4K(i)\), where
\(P(i)=\sum_a(2z_{i,a}-1/2)^2\) and
\(K(i)=\sum_a H(z_{i,a})\).
For real \(0\le i\le4\) the latter is convex. Its affine chord \(L\)
has nonnegative concave gap \(G=L-K\) vanishing at both endpoints.
If all five values of \(F\) are in a common interval of width \(w\),
then \(G(2)=(F(x_0)+F(x_4))/2-F(x_2)\le w\).
Concavity gives \(G(1),G(3)\le3G(2)/2\). Consequently the quadratic
\(Q=P-4L\) satisfies
\[
 0\le E(x_i)-Q(i)\le6w,\qquad \Delta^2Q=2\|v\|_2^2.
\]

## Capturing mass with coarse polynomial labels

For a uniform point in the box, both additive observables have
variance \(O(d)\). Fix intervals of length \(C_0\sqrt d\) around
their means that simultaneously retain probability at least
\(1/2\). Slicing the \(F\)-interval into bins of length at most \(w\)
therefore leaves one bin with mass \(\gg(2/3)^d w/\sqrt d\)
while retaining the central \(E\)-interval.
Take \(T=256w\) and an extremizing label set \(A\subset[1,M]\).
Accept the points having \(|E(x)-(a+Tb)|<T/64\) for some \(b\in A\).
Integrating in the common offset \(a\) over an interval containing all
translations for the retained central \(E\)-values costs \(O(\sqrt d)\)
in length, since \(TM=O(\sqrt d)\). Each point accepts total offset
length \(T|A|/32\), giving the claimed mass.

On a retained five-term progression the rounded labels satisfy
\[
 \big|b_i-(Q(i)-a)/T\big|\le 1/64+6/256<1/8.
\]
Both integer third differences vanish by the triangle inequality.
Thus all labels equal a single integer. On any adjacent triple the
same bound gives \(|\Delta^2Q|\le4T(1/64+6/256)=40w\), so
\(\|v\|_2^2\le20w\).

For \(w=d^{-\gamma}\), \(0\le\gamma\le1\), the ordinary sphere
construction for quadratic progressions bounds
\(r_{5,2}(M)/M\ge\exp(-C\sqrt{\log(2d)})\).
This controls all torus slopes on a set of measure at least
\((2/3)^d d^{-1/2-\gamma-o(1)}\). Transferring to an interval of
\(N\) integers by a single random slope requires a much smaller
squared-slope threshold of order \(dN^{-2/d}\).
No implication for the existing leading coefficient or polynomial
prefactor in the unrestricted integer problem follows from this
coarse estimate alone.
