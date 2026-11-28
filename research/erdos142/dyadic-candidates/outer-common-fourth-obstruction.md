# Why a common fourth-difference detector cannot replace the outer five-term gate

Put $I=[0,2/3)$, with physical circle coordinate $x$. The outer argument
uses the folded slope $2\theta$ and must detect when the ordinary even
endpoints $x_0,x_4$ lie on opposite sides of the seam $1/2$. There is an
exact periodic obstruction to doing this by a scalar with nonnegative
fourth difference on every retained five-term progression. The result
continues to hold with the usual seam erosion.

Let $I_\epsilon=I\setminus[1/2-\epsilon,1/2+\epsilon]$. Choose any
integer $q>12$ with $\epsilon<1/(4q)$, set $h=1/(2q)$, and let
$\alpha=h/2$. Consider the $q$ residues
$$
 r_i=(\alpha+ih)\pmod{1/2},\qquad 0<r_i<1/2 .
$$
Every residue is at distance at least $h/2>\epsilon$ from either end.
Suppose $g:I_\epsilon\to\mathbb R$ satisfies
$\Delta^4g=g_0-4g_1+6g_2-4g_3+g_4\ge0$ on all modular five-term
progressions with terms in its domain.

For any $r_i<1/6$, both $r_i$ and $r_i+1/2$ are retained. The
two opposite period-two five-tuples show that their $g$ values agree.
Every cyclic block of five successive $r_i$ therefore has fourth
difference at least zero in the cyclic word $G_i=g(r_i)$. To check
this, lift the block to an ordinary progression of step $h$, beginning
with $r_i$. Its last real representative is strictly below $1/2+4h<
2/3$. Any value above $1/2$ projects to one of the duplicated residues
and has the same $g$ value. All five points avoid the trimmed seam.

Summing the $q$ cyclic fourth differences gives zero term by term.
Hence every one vanishes, including the actual ordinary five-term
progressions for which the lifted first and last points lie on opposite
sides of $1/2$. In fact the cyclic word is constant, since the kernel
of a positive power of the cyclic difference on a finite real cycle is
the constant functions. This rules out any positive crossing penalty
of this sign, with arbitrary dependence of $g$ on $\epsilon$.
The product analogue follows by freezing all other coordinates to
retained constants, so a joint function on a product cannot give this
operator a positive crossing penalty either.

On the untrimmed interval the same argument applies with arbitrary
initial phases avoiding the endpoints. For each $q>12$ it forces
$1/(2q)$-periodicity after identifying the two equal overlaps. A
measurable locally bounded $g$ with all of these periods is constant
almost everywhere. No regularity assumption is needed for the finite
trimmed obstruction.

A related warning about raw energies is exact. For any five-term circle
progression in $[0,2/3)$ put $v=x_2-x_0$. Its true representatives obey
$$
 x_i=x_0+i v/2+h_0\,1_{i\ {\rm odd}},\qquad
 h_0\in\{-1/2,0,1/2\}.
$$
The even terms form an ordinary progression. The two odd linear
interpolates can both be the observed values; otherwise both need a
half-turn, and their difference $v$ has magnitude strictly below $1/3$.
One interpolate below $1/6$ and the other above $1/2$ is then impossible,
so both half-turns have the same sign. In a product, the raw squared
norm thus has the form $P_2(i)+1_{i\ {\rm odd}}Q_1(i)$. Fitting the
three even values by a quadratic and then the two odd residuals by an
affine function shows that this class of formal five-tuples has full
dimension five. The known inner label set excludes actual degree-two
polynomial progressions; it cannot be applied merely by citing this
quasipolynomial shape.
