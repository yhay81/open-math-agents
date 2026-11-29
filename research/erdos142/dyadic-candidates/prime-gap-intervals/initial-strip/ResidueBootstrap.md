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
