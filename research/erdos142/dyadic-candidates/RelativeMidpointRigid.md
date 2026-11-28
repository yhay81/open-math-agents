# A full-rank midpoint system containing an arbitrary extremal four-progression-free set

Let $r_k(N)$ be the largest cardinality of a subset of $[1,N]$ having
no nonconstant $k$-term arithmetic progression. For finite $S$ let
$M_S$ have one row $e_x-2e_y+e_z$ for each $x<y<z$ in $S$ with
$x+z=2y$.

**Theorem.** For every $M\ge 1$, a translate of any nonempty four-term
progression-free $A\subset [1,M]$ embeds in one residue class of a
four-term progression-free $S\subset [1,14M+5]$ by an affine map of
slope 7. The set $S$ has
$$
 \ker_{\mathbb R} M_S=\mathrm{span}_{\mathbb R}\{1,x\},\qquad
 \ker_{\mathbb Z} M_S=\mathbb Z1+\mathbb Z x .
$$
The construction adds $O(M^{\log_7 4})$ points. In particular, for
every $N\ge257$ there is such an $S\subset[1,N]$ with
$|S|\ge r_4(N)/15$. On the sequence $N_n=14(7^n-1)/3+5$,
$n\ge2$, the factor 15 improves to 10.

**1. A rigid digit set.** Put $D=\{0,1,2,4\}$, and let $B$
consist of the nonnegative integers whose base-seven digits belong to $D$.
Modulo seven, multiplication by 2 preserves $D$. The six possible
nonzero common differences are $\pm1,\pm2,\pm4$. After reversal and
multiplication by a power of 2 it suffices to check four consecutive
residues, and none belongs entirely to $D$. Thus $B$ has no
nonconstant four-term progression. Indeed, at the least base-seven digit
where the common difference is nonzero, the four digits would give a
four-term progression in $D\bmod7$. Equivalently, if the common
difference is divisible by seven, remove the common last digit and
iterate.

Every $x\in B\setminus\{0,1\}$ equals $2v-u$ with
$u<v<x$ in $B$. If a digit is 2 or 4, replace it by 0 for $u$
and by half its value for $v$, keeping all other digits fixed. Otherwise
all digits are 0 or 1. Take the highest 1 and the digit immediately
below it. Their two-digit value is 7 or 8. Use $7=2\cdot4-1$ or
$8=2\cdot4-0$ in these positions, keeping the other digits fixed.
Induction shows that any real-valued map on any prefix
$B\cap[0,L]$, $L\ge1$, preserving all its midpoint equalities,
has the form $b+mx$. This also follows for functions valued in a
real vector space, coordinate by coordinate.

The digit sums $D+D\supseteq\{0,1,2,3,4,5,6\}$ imply
$B+B=\mathbb Z_{\ge0}$ by a digitwise decomposition with no carries.
In particular, writing $C=B\cap[0,2M]$ gives
$[0,2M]\subseteq C+C$. The endpoints in a decomposition of $w\le2M$
are nonnegative and hence at most $w$.

**2. Extension.** Translate $A$ so that $\min A=1$, preserving
$A\subset[1,M]$. Temporarily work with the unshifted set
$$
 S_0=(7C+0)\cup(7C+2)\cup(7C+4)\cup(7A+1).
$$
The last-digit test forces every possible four-term progression to stay
in a single class. Each class is a copy of a four-term progression-free
set. Take $S=1+S_0$ at the end.

Let $f:S_0\to\mathbb R$ preserve midpoint equalities. On each class
$r=0,2,4$, step 1 gives $f(7t+r)=b_r+m_r t$.
The progressions with middle 8 and endpoint pairs $(0,16)$ and
$(2,14)$ give $m_0=m_2=m$, using $0,2\in C$.
At each $t\in C$, the progression with residues 0, 2, 4 gives
$b_4=2b_2-b_0$ and $m_4=m$, by taking $t=0,1$.
For $a\in A$, write $2a=u+v$ with $u,v\in C$. Then
$7u,7a+1,7v+2$ is an ordinary progression in some orientation, so
$$
 f(7a+1)=(b_0+b_2)/2+ma.
$$
Finally, the progression $0,4,8$ gives
$b_0+(b_0+b_2)/2+m=2(2b_2-b_0)$, or $m=7(b_2-b_0)/2$.
This proves $f(x)=b_0+dx$ on all of $S_0$, with
$d=(b_2-b_0)/2$. Every affine function conversely preserves midpoints.
For integer values, $2d=f(2)-f(0)$ and $7d=f(7)-f(0)$ are integers,
whence $d=7d-3(2d)$ is an integer as well. Translation leaves this
kernel description valid.

The support of $S$ is contained in $[1,14M+5]$. There are at most
$4^{1+\lfloor\log_7(2M)\rfloor}=O(M^{\log_7 4})$ integers in $C$.
For $N\ge257$, put $M=\lfloor(N-5)/14\rfloor\ge18$.
Then $N\le14M+18\le15M$. Partitioning $[1,N]$ into at most
15 intervals of length $M$ proves $r_4(N)\le15r_4(M)$.
Choose $A$ extremal. For $M=(7^n-1)/2$, take $C\subset[0,7^n-1]$
as before. Its maximum is $2(7^n-1)/3$, so the smaller displayed
$N_n\le10M$ suffices as soon as $n\ge2$.

**3. Implication for the spherical extraction route.**
For any dimension $d\ge1$, an injective map $F:S\to\mathbb R^d$
respecting *all* ordinary three-term progressions has image on the
affine line $F(x)=v+xw$, $w\ne0$. Each sphere for any positive
definite inner product meets that line in at most two points, even
if its center is chosen separately. Thus a covering by such level sets
needs at least $\lceil |S|/2\rceil$ levels. The same conclusion
persists if a different globally midpoint-preserving injection is used
for each sphere. For these $S$, the required number is far above
$O((N/|S|)^{1/2})$. For instance, a digit prefix of $B$ alone gives
$r_4(M)\gg M^{\log_7 4}$, with $\log_7 4>1/2$.
Every nonconstant integer-valued midpoint coordinate has oscillation
at least the diameter of $S$.

This rules out a uniform single-domain exact midpoint-sphere
construction even at constant fraction of the ambient extremum.
A reduction allowing removal of exceptional triples, deletion of the
added digit classes, or local maps on separate pieces can still apply.
The relative comparison between $r_4$ and $r_3$ remains open.

## A square-root-size alternative

There is also an extension with at most $12\sqrt{2M}+3$ added points in
$[1,28M+5]$. If $A$ is extremal, this gives $|S|\ge r_4(N)/29$ at
every $N\ge929$. The square-root exponent is optimal for the intermediate
requirement that every one of $M$ candidate points be anchored by a
midpoint of two points in the added classes.

Let $E$ consist of the nonnegative integers with base-four digits 0 or 1,
and $K=E\cup2E$. The set $E$ is three-term-progression-free. Remove
common last digits until the common difference is nonzero modulo four.
A nonzero step modulo four cannot keep three consecutive terms in
$\{0,1\}$. To show $K$ is four-term-progression-free, suppose a
progression has positive common difference $d$. If $d$ is odd, its four
terms cover all residue classes modulo four whereas $K$ avoids class 3.
If $d$ is even and the terms are odd, all four belong to $E$.
If $d$ and the terms are even, halve the progression. Every even
member of $K$ halves to a member of $K$, since an even element of $E$
is a multiple of four whose quotient by four lies in $E$.
Descending on $d$ gives the assertion.

Put $E_T=E\cap[0,T]$ and $C_T=E_T\cup2E_T$. Every integer
$0\le w\le T$ has the form $u+2v$, $u,v\in E_T$, by splitting its
binary expansion into the even and odd bit positions. Thus $C_T+C_T$
contains $[0,T]$. For $T\ge1$, the number of elements in $E_T$ is
at most $2^{1+\lfloor\log_4 T\rfloor}\le2\sqrt T$, so $|C_T|\le4\sqrt T$.

To see rigidity put $g=f-f(0)$. Midpoints $0,x,2x$ show
$g(2x)=2g(x)$ whenever $x\in E_T$. If $x,y\in E_T$ have disjoint
base-four digit supports and $x+y\le T$, the progression
$2x,x+y,2y$ shows $g(x+y)=g(x)+g(y)$. For $4^{j+1}\le T$, the
progression $0,2\cdot4^j,4^{j+1}$ and the doubling relation give
$g(4^{j+1})=4g(4^j)$. Induction on the number of nonzero digits
now gives $g(x)=xg(1)$ on $E_T$, and doubling extends it to $C_T$.

In the four-residue construction take $C=C_{2M}$. It contains
$0,1,2$, and has maximum at most $4M$. The proof of the two kernel
identities applies verbatim. For $M=\lfloor(N-5)/28\rfloor\ge33$,
we have $N\le28M+32\le29M$. On the special sequence $M=(4^n-2)/2$,
one may instead take $E$ with at most $n$ digits. Then
$K_n+K_n\supset[0,4^n-1]$ and $\max K_n=2(4^n-1)/3$.
This yields $|S|\ge r_4(N)/10$ at $N=14(4^n-1)/3+5$ as soon as $n\ge3$.
For the lower bound on the required number of anchoring points, a set
of $L$ points determines at most $L(L+1)/2$ distinct unordered pair
sums. This optimality statement concerns the general midpoint-coverage
step alone.

## Integral generation from two consecutive seeds

The base-seven construction admits a stronger statement. Starting at
$7,8\in S_0$, adjoin a new endpoint $2v-u\in S_0$ whenever $u,v$ are
already known. This process reaches *every* point of $S_0$. Consequently
every midpoint-preserving map to any abelian group $G$ has the form
$f(x)=c+xd$ on $S_0$, even when $G$ has 2-torsion. The midpoint row
matrix has a maximal square minor equal to $\pm1$ and all its
nonzero Smith invariants are 1.

First adjoin the endpoints in the following order.
Each line gives the new point as twice an old point minus another old point.

| New point | Calculation |
|---:|---|
| 9 | $2\cdot8-7$ |
| 11 | $2\cdot9-7$ |
| 14 | $2\cdot11-8$ |
| 2 | $2\cdot8-14$ |
| 4 | $2\cdot9-14$ |
| 0 | $2\cdot2-4$ |
| 16 | $2\cdot8-0$ |
| 18 | $2\cdot9-0$ |

These points exist for every $M\ge1$, since $0,1,2\in C$ and
$1\in A$. This includes the two seeds $r,r+7$ for each of the three
classes $r=0,2,4$. The forward-generation argument in part 1 then
produces $7C+r$ in each class.

For the last class we use a signed digit representation. Every integer
$x\ge1$ has $x=2s-t$ with $s,t\in B$, $t\le2x$ and $s\le3x/2$.
Read the base-seven digits of $x$ from least to most significant,
starting with a carry of 0. For the current digit plus the incoming
carry $j$, use the following digit pair $(s_i,t_i)$.

| $j$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| $(s_i,t_i)$ | $(0,0)$ | $(1,1)$ | $(1,0)$ | $(2,1)$ | $(2,0)$ | $(0,2)$ | $(4,2)$ | $(4,1)$ |
| outgoing carry | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |

After the highest digit has been processed, feed a zero digit if the
carry is still 1. The step $j=1$ then terminates it.
Each digit satisfies two relations, with $d_i$ the input digit,
$c_i$ the incoming carry and $c_{i+1}$ the outgoing carry:
$$
 d_i+c_i=2s_i-t_i+7c_{i+1},\qquad
 4s_i-3t_i\ge c_i-7c_{i+1}.
$$
For the inequality the only negative table entry is $-6$ at $j=5$,
where $c_{i+1}=1$; in every other row with $c_i=1$ the entry is at
least 1. Summing both relations against $7^i$ cancels all carries and
gives $x=2s-t$ and $4s-3t\ge0$. Therefore $t\le2x$ and $s\le3x/2$.
For $x=0$ take $s=t=0$.

Apply this construction to $x=a-1$ for each $a\in A$. Both $s,t$
belong to $C$ and
$$
 7a+1=2(7s+4)-7t .
$$
This produces every remaining point from the first three classes.
An affine map agrees with any given midpoint-preserving map on
the adjacent seeds after setting $d=f(8)-f(7)$ and $c=f(7)-7d$.
Induct on endpoint additions. Finally, order the generated points by
insertion time and take the row used at each insertion, restricting
to the columns other than the two seeds. The resulting square matrix
is lower triangular with diagonal entries 1 (after orienting each
row). Its determinant is 1. This proves the Smith assertion.

[Lean verification](RelativeRigid.lean) of the real and integral digit rigidity, the interval embedding and the internal real-map formulation. From the event formal-conjectures project pinned to Lean 4.33.1 and its Mathlib, run `lake env lean /path/to/RelativeRigid.lean`. The five printed theorem axiom lists contain only propext, Classical.choice and Quot.sound. The small backbone and general abelian group strengthenings have written proofs above. [Finite test and digit certificate](check_relative_midpoint_rigid.py).
