# Inclusion rigidity for extensions of the signed three-term block

Let $B$ be the open signed block of CubeJerry, of area
$E_*=(17-6\sqrt2)/28$. Write $s\in[0,1)$ and $t\in\mathbb T$ for
height and angle. An extension may use arbitrary measurable angular
sets and an arbitrary real primary height on new points.

**Theorem.** Suppose $T_n\subset\mathbb T^2$ are measurable, with
$|B\setminus T_n|\to0$. Assume the following ordering and angular test.

1. On $T_n$ there is a measurable real height $H_n$, agreeing with $s$
   almost everywhere on $T_n\cap B$. Every torus midpoint $x+z=2y$ of
   three retained points satisfies $H_n(x)+H_n(z)\ge2H_n(y)$.
2. At almost every height $s$, on the slice of $T_n$ where $H_n=s$,
   there is a bounded-above real function $F$ and some integer $m\ge1$
   and constant $c>0$ such that every angular midpoint triple satisfies
   $$F(t_1)+F(t_3)-2F(t_2)\ \ge\ c\|m(t_1-t_3)\|_{\mathbb T}^2.$$
   The function, multiplier and positive constant may depend on $n,s$.

Then $|T_n\setminus B|\to0$. In particular, an enlargement of fixed
positive area requires deleting a nonvanishing area of $B$, or changing
its primary height on a nonvanishing part of the old block, or leaving
these geometric tests. This is an inclusion result for a class of torus
constructions, rather than an extremal upper bound on all blocks or on
$r_3$. The canonical eroded blocks are within its scope: take $H_n=s$,
then use their verified curved angular statistic on equal-height triples.
In particular this formulation does not require the limiting open block
itself to admit a curved angular potential.

## Three polygon covers

Use the signed block, its constants $b,R,J,U,V$, and its 12 convex
trapezoidal or triangular pieces as in [the polygon implementation](signed_sumset_exact.py).
A torus triple has raw height defect $d=s_x+s_z-2s_y\in\{-1,0,1\}$.
The following covers concern points outside finitely many line segments.
Each representation in the relevant open polygons has a positive-area
set of choices of its other two witnesses.

* Every point is an **endpoint** of an ordinary-height ($d=0$) triple
  whose other two points lie in $B$. The polygons $2P-Q$ with no
  vertical wrapping and arbitrary angular integer translates cover the
  target square. The exact computation uses 292 translated polygons
  and 34 certified vertical subslabs.
* Every point is a **midpoint** of a torus triple whose endpoints lie
  in $B$, by the preceding [full sumset cover](signed-sumset-coverage.md).
* If a point outside $B$ is neither an endpoint nor a midpoint of any
  $d=-1$ triple with two other points in $B$, it lies in one of three
  bands. Two are $R<s<1/2$ and $s=1/2+u$, $J<u<V$. There the old
  angular section has measure exactly $1/2$. The third is
  $$s=1/2+u,\qquad 0<u<J,\qquad d_u<t<-\ell(u),$$
  where $d_u$ is the upper endpoint of the old negative angular arc,
  and $\ell(u)=1/2-bR+bRu$. To check this, cover the square by the
  original $B$, the two height strips, the displayed quadrilateral
  and the two kinds of forbidden polygon. The latter are
  $$\left((s_x+s_z+1)/2,(t_x+t_z)/2+k/2\right),\qquad
    (2s_y-s_z-1,2t_y-t_z+k)$$
  for $k\in\mathbb Z$, with both old points in $B$. This certificate
  uses 124 translated polygons and 23 certified slabs.

For both new covers the [standard Python checker](check_three_inclusion_maximal.py)
uses arithmetic in $\mathbb Q(\sqrt2)$. It slices at vertices of all
convex polygons, chains affine intervals covering the complete angular
range, and checks the interval chain up to the endpoints of every
subslab. Interiors of these Minkowski polygons come from interiors of
their two source polygons. The angular section lengths in the two
half-full strips are checked at every breakpoint and are affine
between them. The result only uses the geometry of the old polygon
and places no interval-count restriction on the proposed extension.

## The new primary height is pinned

Write $K_n=T_n\cap B\cap\{H_n=s\}$ and $\epsilon_n=|B\setminus K_n|$.
For a proposed point $w$, let $k=H_n(w)-s_w$. An ordinary endpoint
representation from $K_n$ implies $k\ge0$. A midpoint representation
from $K_n$ gives $2k\le d\le1$, so $k\le1/2$. The two preceding covers
therefore give $0\le k\le1/2$ away from an exceptional set of measure
$o(1)$. Indeed for any fixed representation type its positive witness
measure in $B$ decreases by at most $2\epsilon_n$ on restriction to
$K_n$. For an endpoint use a free midpoint variable $y$ and
$z=2y-w$; for a midpoint use a free endpoint $x$ and $z=2w-x$.
Both transformations preserve normalized Haar measure. The measure of
the event $0<h(w)\le2\epsilon_n$ tends to zero for every measurable
witness measure $h$. There are only finitely many types here.

An endpoint of a negative-height triple would need $k\ge1$. A midpoint
would need $k\le-1/2$. Thus, apart from $o(1)$ area, every new point
lies in the three advertised bands. In all three it in fact has
$k=0$, up to another $o(1)$ exception. To see this, the same-height
ordinary angular midpoint representations by old points force $k\le0$.
On the last band, write the old two angular intervals as $(a,b')$ and
$(c',d_u)$. For every proposed $d_u<t<-\ell(u)$, one has
$a+c'<2t<b'+d_u$, as checked below. On a half-full fibre $D=B_s$,
the intersection $D\cap(2t-D)$ has positive measure for almost every
$t$. Otherwise $2t-D$ agrees with the complement of $D$ modulo null
sets. The differences between two such $2t$ stabilize $D$. This
stabilizer is finite because $D$ is a nonconstant finite union of
intervals and its finite set of essential endpoints is preserved.
For almost all $t$ the witness measure is thus positive. These
arguments survive deletion of $B\setminus K_n$: along any subsequence
one may pass to a further subsequence on which the missing angular
measure tends to zero at almost every $s$, by Fubini. The same
$2\epsilon$ witness-loss argument at each fixed height, followed by
bounded convergence, is sufficient.

## A maximum principle for an angular fibre

If a measurable $D\subset\mathbb T$ has measure greater than $1/2$,
every $y\in D$ has $|D\cap(2y-D)|\ge2|D|-1>0$. More generally,
suppose a measurable $K$ has $|K\cap(2y-K)|\ge\eta>0$ for every
$y\in K$. If $D$ omits less than $\eta/4$ of $K$, each $y\in D\cap K$
has at least $\eta/2$ measure of partners $x\in D\cap K$ whose
reflections $z=2y-x$ are also in $D\cap K$. For each integer $m\ge1$,
the set of $x$ with $\|m(x-z)\|_{\mathbb T}<\eta/8$ has measure
$\eta/4$, because $x\mapsto 2m(x-y)$ preserves Haar measure.
A curved angular statistic would consequently give
$\max(F(x),F(z))\ge F(y)+c(\eta/8)^2/2$. Taking $y$ arbitrarily
close to the supremum on $D\cap K$ contradicts boundedness.

In a half-full strip this already rules out a fixed positive added
angular measure when the old fibre is retained up to $o(1)$. For the
remaining strip fix $0<u<J$. The following endpoint comparisons
are strict in the interior:
$$
 2d_u=a+c',\quad
 a+c'<2a<b'+d_u,\quad
 2c'<2b'-1<2d_u,\quad
 2a<2c'+1<2b'.
$$
Also $-\ell(u)-d_u<d_u-c'$ and $-2\ell(u)<b'+d_u$.
All expressions in these comparisons are affine on $[0,J]$; the
checker compares them at both ends, with a strict interior comparison
following if just one end is an equality.

Suppose new points of positive angular measure are kept in a fixed
compact interval $I\subset(d_u,-\ell(u))$. Let $W\subset I$ be a
compact subset of those points of measure at least $\delta>0$. Trim
a sufficiently small distance $\tau>0$ off both ends of the two old
open intervals and denote their union of closed cores by $K_0$.
Put $K=K_0\cup W$. There is a fixed $\eta=\eta(u,I,\delta)>0$ such
that $|K\cap(2y-K)|\ge\eta$ everywhere on $K$, uniformly over $W$.
Here are the endpoint details.

* The first three strict comparisons give positive-measure old angular
  representations of $a,b',c'$ by pairs from the interiors of the old
  two arcs. They persist in neighbourhoods of these endpoints after a
  sufficiently small trimming. The representation for $b'$ uses the
  negative arc twice, with one angular wrap; the one for $c'$ uses
  the positive arc twice.
* For $y$ close to $d_u$, every $w\in W$ has $2y-w$ in the interior
  of the negative core. This follows from $I\Subset(d_u,-\ell(u))$
  and $-\ell(u)-d_u<d_u-c'$. Hence there are at least $\delta$ measure
  of partners. All other portions of the old cores stay a fixed
  positive distance from the original endpoints and have ordinary
  near-diagonal partners of uniformly positive measure.
* For $y\in W$, the inequalities $a+c'<2y<b'+d_u$ hold with a fixed
  margin depending on $I$, so one partner from each old core gives
  a uniformly positive interval of representations.

The angular maximum principle survives $o(1)$ deletions from the two
old arcs even if the multiplier and the statistic vary with the
deletions.

For completeness, if the new area failed to tend to zero, take a
subsequence with new area bounded below. After the preceding negligible
exceptions have been discarded, boundedness of fibre lengths and
reverse Fatou give a height in one of the three open bands with
positive limsup of new angular measure and missing old angular measure
tending to zero. On the last band a fixed compact $I$ as above retains
a positive amount along a subsequence, since the complementary two end
strips have arbitrarily small total length. Apply the appropriate
maximum principle. This proves the theorem.

This obstruction leaves open reorganizations that replace a positive
part of the polygon or change its original primary ordering. It provides
no improvement of the currently verified exponent coefficient. The
published EHPS block has area approaching $7/24$, whereas the event's
signed construction attains the stronger limiting area $E_*$.
[EHPS primary paper](https://arxiv.org/abs/2406.12290) ·
[CubeJerry's original signed block](https://github.com/CubeJerry/open-math-agents/blob/50e0981c35948e12cbb9f77a06b22bf19d5eb27f/research/erdos142-20261128/round2/signed-six-width-continuation.md)

## Uniform version for the entire optimal face

In the theorem one can replace $B$ by a *different maximizing signed
six-width profile $B_n^*$ at each $n$*: if $|B_n^*\setminus T_n|\to0$,
$H_n=s$ on almost every retained old point, and the same two tests hold,
then $|T_n\setminus B_n^*|\to0$. This includes the earlier signed block
and the variable plateau profiles of the weighted-shell refinements.

Here is a single certified common core $C$. Use the angular reflection
and common angular translation that put the scalar parameter of the
[optimal-face classification](six-width-optimal-face.md) in the frame
of the canonical polygon. Rotate or reflect $T_n$ by the same isometry;
all the hypotheses and area differences are invariant. In that frame,
start with the displayed canonical $B$ and do the following.

* For $R<s<1/2$ keep the canonical left angular endpoint and reduce the
  right endpoint by $b(s-R)$.
* For $J<u<V$ move the left endpoint of **each** canonical upper arc to
  the right by $b\min(u-J,V-u)$ and keep both right endpoints.
* Elsewhere keep the canonical intervals.

To check containment in every maximizer, the slope called $r$ in the
face classification is $2b$ here. The freely shifted lower intervals
are the canonical interval translated to the left by an arbitrary
amount in $[0,b(s-R)]$. On the other central strip the upper positive
and negative left endpoints increase by $\xi/4$ and $\zeta/4$,
respectively, and both right endpoints increase by $(\xi+\zeta)/8$.
The parameters are nonnegative and
$\xi+\zeta\le4b\min(u-J,V-u)$. The additional face cap can only reduce
the permitted shifts. The scalar gauge is a common angular translation
on all intervals, as is immediate from the coefficients of the
scalar in the classified widths.

Run the checker with its default settings. Using **only points of $C$**
as old witnesses, the ordinary endpoint cover needs 288 polygons and
34 certified subslabs, the ordinary torus sum cover needs 155 polygons
and 29 subslabs, and the same upward-safe residual cover needs 124
polygons and 23 subslabs. In that last cover it uses the common core
as an allowed piece, the two full height strips, and the same narrow
quadrilateral. Outside the full strips, every aligned maximizer equals
$B$. Thus the argument pinning $0\le k\le1/2$ and localizing all
additional points uses these *fixed* sets of witnesses, uniformly in
the changing maximizer.

For the final fixed-height argument, take the subsequence and the
height with persistent extra angular mass immediately after applying
those three common-core covers. Ensure along the subsequence that
the missing old angular measure and the globally negligible exceptional
fibres both tend to zero at almost every height. On the narrow
quadrilateral the old fibre is fixed, so its maximum-principle proof
already applies. In either half-full strip the old fibre is a union of
at most two intervals of total length exactly $1/2$. At the selected
height, pass to a further subsequence along which their endpoints
converge. The fibres then converge in $L^1$ to a half-full finite union
of intervals $D$. The subset of retained points of primary height $s$
contains $D$ with $o(1)$ omissions. Almost every angular point is an
ordinary midpoint of two interior points of $D$ with positive partner
measure. These witnesses persist outside an exceptional angular set of
size $o(1)$, pinning the persistent extra mass to $k=0$. The
half-circle maximum principle gives the contradiction. No convergence
of the profiles as functions of height is needed.

The [separate published-on-desk weighted-shell construction](https://github.com/zeemy23/open-math-agents/blob/8854e183a6466b5a14e166ab82e437ef7b500950/research/erdos142/torus-bound/LowerBound.md)
uses area-preserving motions within the half-full central strip and
reports the logarithmic factor $(\log N)^{0.17067648\ldots}$ at the
same leading coefficient. The uniform obstruction applies to additions
to those polygons and coexists with that polynomial improvement.
