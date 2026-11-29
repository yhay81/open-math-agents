# Removing one logarithm from the exact plateau

Let $p$ be the largest prime at most $k=p+g$, $w=\log p$, $N=p(k-1)+s$, $1\le s\le p$. For large $p$, a minimum hitting set at prime length has size $p+s-1$ and the full-column classification for $s\le c p/w^2$. At composite length $g\ge1$ the corresponding size is $k+s-3$ with the interior-column classification if
$$
 s\le c\min(p/w^2,p/(gw)).
$$
Together with the divisor construction, the first break of the composite plateau has order $p/(g\log p)$ throughout $g\ge\log p$. All constants are absolute. The new step below tests the missing rows of a partly filled column against many almost-divisors of $p-1$.

## Coarse concentration and notation

Let $A$ be a hitting set at or below the claimed size, $h=|A|$, $\lambda=h-p+2$. For any prescribed small constant $\delta>0$, the proof of [PolynomialColumn.md](PolynomialColumn.md) gives one column $C$ with $B=|A\setminus C|\le\delta p$ whenever $\lambda\le c_\delta p/w^2$. To check the change in tolerance, use $T$ the largest power of two at most $p/(Kw)$, $R=\lceil10\log k\rceil+2$, and $R_0=\max(R,\lceil32k/T\rceil)$. The curve-label error is $O(Kw^2\lambda+p/K)$ and the nonlinear error is $O(k\lambda/T+\lambda)$. The final modulus $d\asymp T/128$ from that proof uses $m=O(\sqrt{Kw})$, giving additional error $O(wm\lambda+wd)$. The same capacity tests apply because $k<2p$, $\sqrt k=o(T)$ and $\lambda=o(T)$. Take $K$ large and then $c_\delta$ small. Baker–Harman–Pintz gives $g=O(p^{0.525})$, so $\lambda\le g+s+2$ satisfies this requirement in our range. [Prime-gap estimate, Theorem 1](https://doi.org/10.1112/plms/83.3.532)

Denote by $H$ the integer row indices of the sites missing from the column. Its length parameter is $m=|H|$. Since $h\ge p-1$ and $|C|\le k$, one has $m=|C|-h+B\le\delta p+g+1$. We prove that $m<\eta p/w$ for any fixed small $\eta>0$ on choosing $c$ sufficiently small. Suppose to the contrary $m\ge\eta p/w$, and retain only the first $p$ rows in $H'=H\cap[0,p)$. This removes at most $g$ sites, so $|H'|=(1-o(1))m$. We identify $H'$ with a subset of the group $\mathbb Z/p\mathbb Z$.

## Every admissible stride would see dense fibres

Fix a large absolute constant $A_0$, say $1000$, let $U=\lceil A_0w\rceil$, and choose a prime $u\in[U,2U]$. Let $C_1$ be a sufficiently large absolute constant and put $J=\lfloor m/(C_1 U^2)\rfloor$. Our stride $d$ is any integer in
$$
 [\lfloor(p-1)/u\rfloor-J,\ \lfloor(p-1)/u\rfloor].
$$
In particular $d\sim p/u$, $0\le p-1-ud\le u(J+1)$, and $1<d<p$.

Every physical residue mod $d$ contains at least $u$ complete consecutive $k$-blocks in its coordinate list, since $N\ge k(p-1)\ge kud$. Reserve one selected site in each of its first $u$ blocks. The total excess is at most $h-ud\le\lambda+u(J+1)$. Thus at most this many residues have a nonsingleton among their first $u$ blocks. Each physical residue contains at most $3u$ column sites for large $p$, since the row indices are successive and $p$ is invertible modulo $d$. Across the bad residues there are at most $O(U\lambda+U^2 J+U^2)$ missing sites.

In a clean residue the first $u$ blocks make a single polynomial run. Its physical polynomial modulo $p$ is identically the column value, or takes that value at most $5\log k$ times, by [the Newton argument](PolynomialColumn.md). In the first case at most $|C_r|-u$ column sites are missing in that residue $r$, where $C_r$ is the ambient column restricted to the residue. Each $|C_r|\ge u$, since any complete $k$-block in that coordinate contains a column site. Hence the total such loss over all pure residues is at most $|C|-ud\le g+1+u(J+1)$. In the second case at least $u-5\log k\ge0.99u$ column sites in the first $u$ blocks are missing. The physical residues correspond bijectively to row residues mod $d$.

For $C_1$ large and $c$ sufficiently small relative to $\eta$, at least $0.8m$ missing sites are in fibres of the second kind. Each of those fibres has at least $0.99u$ missing sites. Passing to $H'$ costs at most $6ug=o(um)$ in the sum of squares (each original fibre has size at most $3u$). Consequently for every such $d$,
$$
 \sum_{r\bmod d}|H'\cap(r+d\mathbb Z)|^2\ge\tfrac12 um .
$$
Every difference of two rows counted here is $j d$ with $|j|\le2u$. Fix a large integer $L$. If $i,j$ are independent uniform integers from $[0,Lu)$, each such difference occurs with probability at least $1/(2Lu)$ when $L\ge4$. Passing to the periodic group can only add coincidences. Therefore
$$
 \mathbb E_{i,j}|H'\cap(H'+(i-j)d)|\ge m/(4L).
$$

## A spectral estimate for randomized near-divisors

Uniformly for $m\ge\eta p/w$, there is a distribution on the above $u,d$ for which every nonzero frequency $a\bmod p$ has
$$
 \mathbb E_{u,d}\left|(Lu)^{-1}\sum_{0\le j<Lu} e(ajd/p)\right|^2< 1/(16L).
$$
Here $e(z)=\exp(2\pi iz)$. We specify absolute constants in the order needed. Choose $L$ large, then fix $\epsilon=1/(100L)$ and $Q_0=\lceil 4/\epsilon\rceil$. Let $P_0$ be the product of the primes up to $Q_0$. Choose $u$ uniformly among primes in $[U,2U]$ and $d$ uniformly among admissible integers equal to $1\pmod {P_0}$. Their number $J/P_0+O(1)$ tends to infinity uniformly.

Write $\alpha=a/p$. Call $d$ resonant if $\|\alpha d\|\le1/(4u)$, where the norm is distance to the nearest integer. Outside resonance the geometric-series bound gives normalized square at most $4/L^2$. We show that the resonance probability is at most $\epsilon+o(1)$.

If no prime $u$ has more than an $\epsilon$ fraction of its choices resonant, this is immediate. Otherwise choose one such $u$. Along the $n=J/P_0+O(1)$ indices of the progression in $d$, two resonant indices differ by some $1\le q\le Q_0$, by ordering the positive-density set. Hence $0<\theta=\|qP_0\alpha\|\le1/(2u)$. In each of the $q$ index classes modulo $q$, the phase moves at each step by $\pm\theta$ modulo one. Counting its crossings of the interval of length $1/(2u)$ bounds the total resonant indices by
$$
 O\big(n/u+n\theta+q/(u\theta)+q\big).
$$
Indeed a list of length $t$ makes at most $t\theta+2$ crossings in its real lift and contributes at most $1+1/(2u\theta)$ sites per crossing. Since $u,n\to\infty$ and $q$ is bounded, the first, second and last terms together are $o(n)$. Thus $\theta\ll_\epsilon 1/(u n)$. Reducing a nearest rational with initial denominator $qP_0$, obtain $a'/b$ such that all prime divisors of $b$ divide $P_0$, $b\le Q_0 P_0$, and
$$
 \beta=ba-a'p\in\mathbb Z\setminus\{0\},\qquad
 |\beta|\ll_\epsilon p/(U J)\ll_{\epsilon,\eta,C_1,A_0} w^2 .
$$
The first denominator is fixed independent of $p$, so it cannot divide $p$ for large $p$; this also excludes $\beta=0$. The same fixed approximation can now be used for all other $u$.

For any admissible resonant pair let $t$ be a nearest integer to $\alpha d$ and $v=bt-a'd$. From $|ud-p|=O(u(J+1))$ and the estimate for $\beta$,
$$
 |\beta-u v|\le b/4+|\beta|\,|ud-p|/p=O_\epsilon(1).
$$
Moreover $v\ne0$. If $v=0$ then $b\mid d$, whereas $d\equiv1\pmod{P_0}$ is coprime to $b$. This forces $b=1$, but then $|\alpha d-t|=|\beta|d/p>(1/4)/u$. Thus each resonant prime $u$ divides one of a bounded number of *nonzero* integers $\beta+h$ with $|h|=O_\epsilon(1)$. Their absolute values are $O(w^2)$, so each has only $O(1)$ prime divisors at least $U\asymp w$. The number of primes in $[U,2U]$ tends to infinity. In the alternative with a rational approximation the resonance probability is therefore $o(1)$, uniformly in $a$. Taking $L$ sufficiently large proves the spectral bound.

## Completing the bootstrap

With unnormalized Fourier coefficients on $\mathbb Z/p\mathbb Z$, orthogonality and the spectral bound show
$$
 \mathbb E_{u,d,i,j}|H'\cap(H'+(i-j)d)|
 \le |H'|^2/p+|H'|/(16L).
$$
Choose $\delta<1/(32L)$ and then adjust the earlier constants. The last bound contradicts $m/(4L)$ because $m/p\le\delta+o(1)$. This proves $m<\eta p/w$. Consequently $B=h-|C|+m\le\lambda+g+m<p/(160w)$ upon choosing e.g. $\eta=1/1000$. At prime length this forces the complete column by the prime-step endpoint test. At composite length, the distance-to-boundary argument and the exact budget in [FirstBreak.md](FirstBreak.md) now give $B\le2s$, then the complete column interior and its classification for $s\le c p/(gw)$. The upper bound for the first break is [the divisor construction](CompositeBreak.md).

## The profile after the first break and a specified adjacent jump

Write $f(N,k)=N-r_k(N)$. For $g\ge1$ and $1\le s\le c p/w^2$ there is an absolute $C$ with
$$
 0\le k+s-3-f(p(k-1)+s,k)\le Cgsw/p.
$$
In particular the plateau can lose only a bounded number of sites for $s=O(p/(gw))$, even beyond its first break. Indeed the known construction with $k+s-3$ sites gives $\lambda\le g+s$ for an optimum. This is sufficient for every stage above through $B<p/(160w)$, without using the smaller restriction on $s$. The prime-step test then gives $m\le2+160gwB/p$, and the exact budget gives $B\le2s$. If the main column is mandatory it contains $k$ sites and requires $s-1$ hits elsewhere. If it is not mandatory it contains $k-1$ sites and requires $s$ hits elsewhere. In both cases the total number of hits is at least $k+s-1-m$, proving the estimate with $C=320$ for large $p$. For prime length the exact answer $p+s-1$ already holds throughout the same range.

For any $1\le s\le p$, set $s' = \min(s,\lfloor c p/w^2\rfloor)$. Monotonicity in $N$ gives, uniformly at all large $k$,
$$
 f(p(k-1)+s,k)\ge k+s'-3-320gs'w/p.
$$
The coefficient $320gw/p$ is $o(1)$ uniformly by Baker–Harman–Pintz. This also removes the lower-end restriction on $s/\sqrt k$ in [the previous rectangular bound](PolynomialRectangle.md).

One can now specify which progression length attains the order $\sqrt N/(\log N)^2$ jump. Use $K,u=K-1,P=p(u)$ and $b=N-P(u-1)$ as in [the adjacent-jump argument](PolynomialRectangle.md). Choose a small absolute $a>0$. If $b\le au/(\log u)^2$, take $j=u-1$. The full-rectangle lower bound at $u-1$ and the column upper bound $f(N,u)\le u+b$ give the required jump for $a$ small. Otherwise take $j=u$. The bound just proved at $s'=\lfloor (a/2)u/(\log u)^2\rfloor$ gives $f(N,u)\ge u+\Omega(u/(\log u)^2)$, while $f(N,u+1)\le u$. Both branches give $r_{j+1}(N)-r_j(N)\gg\sqrt N/(\log N)^2$ for every sufficiently large integer $N$, consequently for every large power of two.

The matching first-break bounds for $g\ge\log p$ apply along infinitely many distinct prime gaps. In fact take any sequence of consecutive primes $p<p'$ with $(p'-p)/\log p\to\infty$, and choose any integer $g$ between $\lceil\log p\rceil$ and $p'-p-1$. Such sequences exist by the large-prime-gaps theorem. [Maynard, Large gaps between primes](https://arxiv.org/abs/1408.5110)

There is also a density statement requiring only the prime number theorem. For any fixed $0<a<1$, at most $(a\log X+1)\pi(X)=(a+o(1))X$ lengths $k\le X$ have $g<a\log p$. Indeed these lengths occur among the first $a\log X+1$ integers at or above some prime $p\le X$. Thus the lower natural density of lengths satisfying $g\ge a\log p$ is at least $1-a$. On those lengths the first break has order $p/(g\log p)$ with constants depending only on $a$, since the two lower scales differ by at most $1/a$. In particular absolute constants suffice on a set of lower natural density at least one half.

There are absolute two-sided constants for the scale $k/(\log k)^2$ itself on a set of lower natural density at least $0.11$. Use Theorem 5 of Bazzanella, Languasco and Zaccagnini with $\lambda=1/4$ and its unconditional $B=3.454$. At least $(1-3.454/8-o(1))X/\log X$ primes $p\le X$ have their next prime beyond $p+(\log X)/4$. Ignore $p<\sqrt X$ and $p>X-\log X$, at a cost $o(X/\log X)$. For each remaining prime take every $k=p+g$ with $(\log X)/20\le g\le(\log X)/4$. These disjoint families each contain $(1/5+o(1))\log X$ lengths. Thus they yield at least $(0.1136-o(1))X$ lengths up to $X$. Their offsets satisfy $(\log p)/20\le g\le(\log p)/2$, so all of these lengths are in the same fixed set with $s_*(k)\asymp k/(\log k)^2$. [Bazzanella, Languasco and Zaccagnini, Theorem 5](https://arxiv.org/pdf/0809.2967)

## Exact counts of every near-extremal layer at prime length

Let $k=p$ be prime, $0\le s\le p$, and $N=p(p-1)+s$. For sufficiently large $p$, if $h\le p+c p/(\log p)^2$, the number of $h$-site hitting sets for $p$-progressions equals the coefficient of $z^h$ in the following polynomial. Sum one term for each available type of full column:
$$
\begin{aligned}
 &s z^p\big((1+z)^p-1\big)^{s-1}(1+z)^{(p-s)(p-1)}
      &&\text{if }s>0,\\
 &(p-s)z^{p-1}\big((1+z)^p-1\big)^s(1+z)^{(p-s-1)(p-1)}
      &&\text{if }s<p.
\end{aligned}
$$
The same coefficient counts $p$-free sets of cardinality $N-h$ by complementation. Indeed, any hitting set in this range contains at least $p-1$ sites from pairwise disjoint progressions. The proof through $B<p/(160w)$ uses only $\lambda=h-p+2\le c' p/w^2$ and $k(p-1)\le N\le kp$. It applies equally to $s=0$ and to sets of any size in the asserted range by reducing $c$. At prime length every missing site from the main column requires an outside hit for each of $\gg p/\log p$ possible prime strides on its longer side, with at most two such strides per hit as in [the endpoint test](PolynomialColumn.md). Thus the main column is full. It is unique since $h<2(p-1)$. Conversely a full column and at least one site of every other mandatory column hit every progression. The only allowed positive step divisible by $p$ is $p$, and every other allowed step runs through all residues. A full column can be one of the $s$ of length $p$ or one of the $p-s$ of length $p-1$. Choose a nonempty subset of each remaining mandatory column and an arbitrary subset of the rest. The disjointness and unique choice of the main column give the formula, also when the coefficient vanishes.
