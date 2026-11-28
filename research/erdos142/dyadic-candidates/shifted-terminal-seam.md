# A terminal block with overlapping even and odd height ranges

For sufficiently large $j$ the construction gives
$$
 r_5(2^j)\ \ge\ c\,2^j j^{-1}2^{-A j^{1/3}},\qquad
 A=3\big(2\log_2(3/2)\log_2(1/P)\big)^{1/3}
   =4.991036014950165\ldots ,
$$
where
$$ P=\frac{4916247029788543}{75244500000000000}
      =0.06533696190138207\ldots .$$
Here $P$ is a certified planar area. This lower bound excludes a
profile with a larger leading coefficient and any fixed power of $j$.
The matching upper growth rate of $r_5$ remains open.

## The region

Use the rational, piecewise-linear functions $g(v),L(u)$ in
[bent24.json](bent24.json), the angular capacity charts of
[the two-interval theorem](FixedProjectionAngularOptimum.md), and set
$$
 e=37/500,\qquad q=1/(4e),\qquad c=-11/100,\qquad T=q+c .
$$
The height range is $0<s<1/4+e$. For $s/e<T$ use the lower interval
$|t|<1/8-g(s/e)$. For $s/e>T$ put $u=s/e-q$, choose the intervals
of total length $H(2L(u))$, and translate both designated physical
centers down by $1/4$. The primary center is $-1/8$ and the secondary
center is $1/8$. The primary displacement interval is $(-L,L)$.
The secondary displacement interval has left endpoint
$-L+\max(0,(10L-1)/8)$ and length
$\min(2L,(1/4-2L)/3,(5-46L)/24)$ when $L<5/46$. At larger $L$ use
only the primary. All chart boundaries and angle endpoints are open.

This constant translation by $-1/4$ preserves quadraticity on the
upper chart and preserves the character $4t\bmod1$. Thus the original
angular fourth-difference sign, equality case and degree preservation
all continue to hold locally.

## Ruling out a negative height fourth difference

Two successive integer third differences of heights of a torus
quadratic lie in $\{-1,0,1\}$ and have opposite signs, since the height
width is less than $1/3$. A negative fourth difference requires
$(1,-1)$. Write the odd offsets as $x,z\in[-1/3,1]$ and the three even
heights divided by $e$ as $a,y,d$. This follows directly from
$$ a=3x+z-3y,\qquad d=x+3z-3y .$$
Indeed $x,z\le1$, $d,a,y\ge0$ imply $x,z\ge-1/3$ and $y\le4/3$.
Reverse time as necessary to arrange $x\ge z$. Then $a\ge d$.

If $a<T$ and $z>c$, all even heights are lower and both odd heights
upper. The whole even configuration satisfies the previous two
height guards, including the orientation $x\ge z$. For same odd
centers the angle combination $3t_1+t_3$ still has half-integer
center. For distinct odd centers the angle combination $2(t_1-t_3)$
still has half-integer center. The former certified inequalities rule
out the configuration. [Exact regular guard replay](check_bent_terminal.py)

It remains to examine two exceptional cases. If $a>T$, put $b=4-T$.
From $3(1-x)+(1-z)+3y=4-a$ the triple $(x,z,y)$ lies in
$$[1-b/3,1]\times[1-b,1]\times[0,b/3].$$
Here the first even endpoint is necessarily upper. If $z<c$, the
inequality $0\le d=x+3z-3y$ puts the triple in
$$ [-3c,1]\times[-1/3,c]\times[0,1/3+c]. $$
Here the second odd height is necessarily lower. The middle even
height is lower in both cases.

The [rational verifier](check_shifted_terminal.py) covers both boxes
by repeated bisection. In a subbox it bounds $a,d$ by interval arithmetic,
using $a\le4$, $d\le4$, $a,d\ge0$ and the applicable chart condition.
It encloses each possible angle interval across its height range.
For a lower interval only the largest allowed height is needed, by
monotonicity of $g$. For the upper primary chart take the largest
$L$; for the secondary chart take the extremal endpoints on its $L$
interval, including its internal breakpoints $1/32,1/10$ and the
endpoint $5/46$. The endpoints are affine between successive breakpoints.

For a choice of five angle intervals $I_i$, let $D$ send five angles to
their two successive third differences. The columns of $D$ are
$(-1,0),(3,-1),(-3,3),(1,-3),(0,1)$. If a torus quadratic exists,
$D(\prod I_i)$ contains a lattice point. For any tested direction
$n$ use the necessary strict bound
$$ n\cdot b<
  \sum_{n\cdot D_i>0}(n\cdot D_i)\sup I_i+
  \sum_{n\cdot D_i<0}(n\cdot D_i)\inf I_i .$$
The ten directions are the two orientations of the normals to the five
columns. The two coordinate directions bound the lattice search in
each box. The verifier subdivides a box if any word and lattice point
pass every tested bound. All 976 visited subboxes are accounted for,
including discarded nodes, and the recursion exhausts both exceptional
ranges. This establishes the height sign without requiring the three
even heights to belong to the lower chart.

## Area and transfer

Let $J$ be determined by the preceding area
$P_0=1/16+(3/52)J=1998175143623/30884355840000$. Since $g$ vanishes
before $v=2<T$, the lower loss is intact and moving the seam gives
$$
 P=\frac{1}{16}+e\left(J+\frac{c+1/3}{4}
       -\int_{-1/3}^{c} H(2L(u))\,du\right).
$$
The verifier integrates the piecewise-affine functions rationally.
The new area exceeds even the $0.06475134508751502\ldots$ upper bound
for the earlier model with $e=3/52$ and its two guards imposed at every
height. Those assumptions are stronger at the overlapping heights.
[Earlier model and upper certificate](TerminalContinuumUpper.md)

The local angular charts and the one-shell transfer are those of the
[quartic-height proof](QuarticHeightShell.md). The new height interval is
still contained in $[0,1/3]$, and the quadratic interpolant from times
$0,2,4$ obeys the same required bound $|p(t)|\le(5/4)/3<1$. The finite
seams and Lipschitz endpoints permit the same $1/m$ trims. The area
enters the exponential factor as $P^m$ and all dimension-dependent
prefactors are as before.

To replay, first check the original ordinary guard inequalities and
then the two exceptional cases with standard Python.

    python3 check_bent_terminal.py bent24.json
    python3 check_shifted_terminal.py bent24.json
