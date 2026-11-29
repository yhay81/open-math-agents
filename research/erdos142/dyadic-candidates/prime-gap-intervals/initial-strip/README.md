# The initial strip above the prime-square boundary

If the distance g=k−p from the preceding prime is at least log p, the first break of the composite plateau occurs at order p/(g log p), with matching lower and upper bounds up to absolute factors. [Row-residue proof](ResidueBootstrap.md) · [Boundary argument](FirstBreak.md)

For prime progression length p the exact plateau extends at least c p/(log p)³ sites after p(p−1), with all maximizing sets classified. A break occurs by C p/log p. A corresponding logarithmic upper bound also holds for the first break at composite lengths. [Lower bound and classification](PolynomialColumn.md) · [Prime plateau exit](PlateauExit.md) · [Composite exit bound](CompositeBreak.md)

Let $p$ be prime, $0\le s\le p$ and $N=p(p-1)+s$. Let $f(N,p)$ be the minimum size of a subset of $[0,N)$ meeting every ordinary $p$-term arithmetic progression of positive step. There is an absolute constant $c>0$ such that, for all sufficiently large primes,
$$
 f(p(p-1)+s,p)=p+s-1\qquad(0\le s\le c\sqrt p/\log p).
$$
For example, $c=1/5000$ suffices. In the entire range $s\to\infty$, uniformly in $p\ge s$, a separate estimate gives
$$
 f(p(p-1)+s,p)\ge p+c'\sqrt{s\log s}
$$
for an absolute $c'>0$. In particular $p+O(s^2/p)$ cannot hold uniformly in the small-strip regime. The arguments use the complete-residue property and local affine rigidity of singleton blocks from [Samuel Korsky, Lemmas 2.1–2.2](https://arxiv.org/html/2606.01780v2#S2).

## Ordinary runs

Let $A$ be a hitting set, $h=|A|$, and $\lambda=h-p+2$. There are at least $p-1$ disjoint full ordinary $p$-blocks, so $\lambda\ge1$, including $h=p-1$. Reserve one selected point in each full block. At most $\lambda-1$ points remain unreserved. Hence at most $2\lambda$ selected points belong to nonsingleton blocks or the terminal block, and the singleton full blocks form at most $\lambda$ runs.

The selected points in an ordinary run have the form $x_i=p(j_0+i)+a_i$, $0\le a_i<p$. The gap cannot exceed $p$, since otherwise the intervening $p$ consecutive sites would be missed. Thus the offsets $a_i$ are nonincreasing **as ordinary integers**. In any $q$ consecutive singleton blocks, partition the $pq$ sites into their $q$ classes modulo $q$. Each class is a $p$-term progression. Since exactly $q$ sites are selected, their residues are all distinct. In particular an affine run of length $m$ with common difference $e$ has no prime divisor of $e$ at most $m$.

A run longer than $C(\log(2p))^{12}$ is affine by Korsky's lemma. On an affine run with $e=p-b<p$, the offsets decrease by $b\ge1$ at each step. Every residue modulo $e$ contains a $p$-term progression because $pe\le p(p-1)\le N$. The run therefore has size at most $h-e+1\le\lambda+b$. The offset range also bounds its length by $1+(p-1)/b$. Combining these bounds shows that **every run of slope different from $p$ has length at most $\lambda+\sqrt p+1$**, provided we count the short nonaffine runs separately. Every run below Korsky's cutoff has length $o(\sqrt p)$.

## A complete column is forced near the boundary

Suppose $1\le s\le\sqrt p/(5000\log p)$ and, for a contradiction, $h\le p+s-2$, so $\lambda\le s$. Put
$$
 u=\lfloor\sqrt p/2\rfloor,\qquad d=\lfloor(p-1)/u\rfloor,\qquad v=p-1-ud.
$$
Then $0\le v<u$, $d\sim2\sqrt p$, and $d<p$. In every residue class modulo $d$, the first $udp$ sites of $[0,N)$ supply $u$ complete coordinate blocks of length $p$. Divide the entire residue class into full $p$-blocks followed by an optional terminal segment. There are at least $ud$ full blocks altogether. After reserving one point in each full block, at most $h-ud=\lambda-1+v<d$ points remain. Consequently some fixed residue $r\pmod d$ has exactly one selected point in **every** full coordinate block. In this residue the entire sequence of full blocks is a single run of length at least $u\gg (\log(2p))^{12}$. Korsky's lemma makes it affine in the coordinate $z$ defined by $x=r+dz$.

Take any ordinary run of slope $p$ consisting of at least $5d$ full blocks. Their union is an interval of length at least $5dp$, in which the selected points are exactly one fixed residue modulo $p$. In the chosen $d$-residue the interval contains at least $5p$ consecutive coordinates $z$. After removing at most $p-1$ from each end, it still contains at least two successive entire coordinate blocks, each of length $p$. Their selected sites have the same residue modulo $p$ in the original variable. Since $p\nmid d$, their coordinate offsets also agree modulo $p$. The two points therefore have coordinate difference exactly $p$. The global singleton run in this residue has slope $p$, so all its selected points lie in one original column modulo $p$. In particular **all ordinary slope-$p$ runs of length at least $5d$ have the same column**.

Outside these long runs there are at most $17\lambda\sqrt p$ points for all sufficiently large $p$. Indeed, there are at most $\lambda$ runs in total. Each short slope-$p$ run has fewer than $5d\le15\sqrt p$ points, each slope below $p$ has at most $\lambda+\sqrt p+1$, each short nonaffine run has $o(\sqrt p)$ points, and the nonrun points number at most $2\lambda$. Since $h\ge p-1$, at least one long slope-$p$ run exists. Denote its column by $C$. The same bound applies to $|A\setminus C|$.

Suppose some $x\in C\cap[0,N)$ is absent from $A$. From $x$, take the longer side of $[0,N)$, whose length in steps is at least $(N-1)/2$. Every prime $\ell\in[p/4,p/3]$ gives a $p$-term progression on this side with endpoint $x$. Reversing the order if necessary makes it increasing. It meets $C$ only at $x$, since $\ell\ne p$ and its length is $p$. Thus some $y\in A\setminus C$ hits it, and $\ell$ divides $|y-x|$. An integer at most $p^2$ has at most two distinct prime factors in $[p/4,p/3]$ for $p>64$. By the prime number theorem this interval contains at least $p/(20\log p)$ primes for all sufficiently large $p$. We obtain
$$
 |A\setminus C|\ge p/(40\log p)>17\lambda\sqrt p,
$$
a contradiction. The entire column $C$ belongs to $A$.

Columns $0,\dots,s-1$ each contain a $p$-term progression of step $p$, so all must be hit. The full column $C$ has $p$ sites if its residue is less than $s$, and $p-1$ otherwise. Counting the other mandatory columns gives $h\ge p+s-1$ in both cases. Conversely take any entire column and one point in each remaining mandatory column. All positive steps other than $p$ are smaller than $p$ here and each such progression visits every column; with $s=p$ one exceptional step $p+1$ is also coprime to $p$. This proves the matching upper bound throughout the strip. For $s=0$, the $p-1$ disjoint ordinary blocks give equality immediately.

## A uniform lower bound from consecutive mandatory residues

For any ordinary run, the part whose offsets lie in $[0,s)$ is a single contiguous final segment, since the offsets are nonincreasing. Korsky's local proof shows that this segment is affine whenever it has length at least $C(\log(2s))^{12}$, with absolute $C$. To check the change in the parameter, write its selected points as $p(j_0+i)+a_i$ as before. The Newton coefficients of orders $j\ge2$ have absolute value at most $2^j s$. The divisibility by every prime up to $j$ still follows from the complete-residue property. The primorial bound forces the interpolating degree to be $O(\log(2s))$. If the degree is at least two, the proof in Lemma 2.2 finds a prime $O((\log(2s))^{12})$ congruent to one modulo that degree and not dividing the leading Newton coefficient. On any sufficiently long segment its values would permute this field, contradicting the power-sum calculation in the lemma. The linear coefficient, which may be large, does not appear in the coefficient-size bound above.

First this gives $\lambda\gg\sqrt s$ for $s\to\infty$. A long segment with slope $p$ hits one mandatory column. With slope $p-b<p$ it hits at most $\min(\lambda+b,1+s/b)\le\lambda+\sqrt s+1$. A short segment has $O((\log(2s))^{12})=o(\sqrt s)$ points. Including nonrun points and at most $\lambda$ runs yields the claim.

Here is the logarithmic improvement. We may assume $\lambda\le s^{2/3}$, since otherwise the asserted lower bound already holds. Set $H=8\lambda$, $m_0=s/(8\lambda)$. Segments with fewer than $m_0$ points together contribute at most $s/8$ mandatory columns. All other segments are affine. Those with $b=0$ contribute at most $\lambda$ columns; those with $b>H$ contribute at most $\lambda+s/8$. For any fixed $1\le b\le H$ put $e=p-b$ and count all remaining segments of slope $e$. If they have lengths $m_i$, then
$$
 \sum_i(m_i-1)\le h-e\le\lambda+b.
$$
Indeed, every one of the $e$ residues has at least one selected point, and these disjoint segments occupy at most one residue per segment. Each such $e$ has no prime factor up to $m_0$, by the complete-residue property. Here $e>1$ for large $s$, since $p\ge s$ and $H=O(s^{2/3})$.

In any interval of $H$ consecutive integers, the number with no prime factor up to $H^{1/8}$ is $O(H/\log H)$, as proved below. We have $H^{1/8}<m_0$ for sufficiently large $s$. Summing the last inequality over the possible $b$ costs $O(\lambda H/\log H)+\lambda$ mandatory points. Together with the preceding cases and the $2\lambda$ nonrun points this gives $s\le s/4+O(\lambda+\lambda^2/\log H)$. Since $\lambda\gg\sqrt s$, this proves $\lambda\gg\sqrt{s\log s}$. Subtracting the constant 2 gives the stated lower bound on $h-p$.

### An elementary interval sieve

Put $z=\lfloor H^{1/8}\rfloor$, $G=\sum_{r\le z}\mu(r)^2/\varphi(r)$, and $y_r=\mu(r)/(G\varphi(r))$. For $d\le z$ define $w_d=d\sum_{d\mid r,\ r\le z}\mu(r/d)y_r$. Möbius inversion gives $w_1=1$ and $\sum_{d\le z,\ r\mid d}w_d/d=y_r$. An integer with no prime factor up to $z$ has $\sum_{d\mid n,\ d\le z}w_d=1$. Summing the square of this quantity over the interval bounds the count above by
$$
 H\sum_{d,e\le z}\frac{w_dw_e}{[d,e]}+O\left(\sum_{d\le z}|w_d|\right)^2
 =H\sum_{r\le z}\varphi(r)y_r^2+O(z^4)
 =H/G+O(z^4).
$$
Here $|w_d|\le z$, and the middle identity follows by expanding $(d,e)=\sum_{r\mid(d,e)}\varphi(r)$. Finally $G\ge\sum_{r\le z}\mu(r)^2/r\gg\log z$: the fraction of integers ruled out by some square $j^2$, $j\ge2$, is at most $\sum_{j\ge2}j^{-2}<1$ in each initial interval. Partial summation proves the logarithmic lower bound. Since $z^4\le H^{1/2}$, the sieve estimate follows.

## Number of minimum hitting sets in the exact strip

The concentration and endpoint argument also applies at equality. Here $\lambda\le s+1$, and the factor $5000$ above leaves room for the additive unit, including $s=0$. Every minimum hitting set contains an entire column; it cannot contain two, since two columns already have at least $2p-2$ sites. At $s=0$ there are exactly $p$ choices. When $s\ge1$, the number of distinct minimum hitting sets is
$$
 s p^{s-1}+(p-s)p^s.
$$
If the complete column is mandatory, choose it in $s$ ways and select one of $p$ sites in each of the other $s-1$ mandatory columns. Otherwise there are $p-s$ choices for the complete column and $p$ choices in each of the $s$ mandatory columns. The construction above verifies every such choice.

At the wider scale of p/log p every individual column has either at most εp or at least (1−ε)p hits, for a sufficiently small constant in the budget. The proof uses an averaged projection inequality on the integer interval. [Proof and constants](ProjectionDichotomy.md) · [Necessary prime strides](EssentialStrides.md) · [Limit of estimates based only on scale comparisons](MultiscaleMetricBarrier.md)

At the one-logarithm scale a dense column is forced to contain every site at prime length, and every interior site under the corresponding composite budget. Only the possibility that all columns are thin remains in this argument. [Dense column argument](DenseColumn.md) · [Spacing of fragments](ColumnFragments.md)

A hitting set of near-minimum size must repeat many macroscopic differences. The corresponding lower bound for their additive energy also applies when every column is thin. [Transport estimate and Sidon consequence](TransportEnergy.md)

Macroscopic limits with conditional atoms have uniform integer-slope line components. A singular continuous model shows a limitation of the moving-window constraints alone. At intermediate scales one can quantify horizontal uniformity within narrow bands of physical columns. [Graph constraints](LimitGraphs.md) · [Atomic components](LimitAtoms.md) · [Diffuse example](DiffuseLimitBarrier.md) · [Intermediate scales](IntermediateColumns.md)
