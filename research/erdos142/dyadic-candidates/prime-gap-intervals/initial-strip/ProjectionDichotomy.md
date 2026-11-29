# A projection dichotomy at the one-logarithm scale

Let $p$ be the largest prime at most $k=p+g$, let $0\le s\le p$, and take $N=p(k-1)+s$. Fix $0<\varepsilon<1/4$. For all sufficiently large $p$, if $A\subset[0,N)$ hits every $k$-term progression and $|A|\le p+c_\varepsilon p/\log p$, then **every** column $C$ modulo $p$ satisfies
$$
 |A\cap C|\le\varepsilon p \quad\hbox{or}\quad |A\cap C|\ge (1-\varepsilon)p .
$$
The constants are uniform over $g$ by the known bound $g=O(p^{0.525})$. There can be at most one column of the second kind. In particular if $|A|-p=o(p/\log p)$ the maximum column occupancy divided by $p$ has distance $o(1)$ from $\{0,1\}$. This constrains the true integer problem throughout the proposed first-break scale. The all-thin alternative remains possible in this argument.

## Interval projection estimate

Let $P=[0,p)\cap\mathbb Z$. Fix $\eta>0$. Put $U=\lceil A_0\log p\rceil$ with $A_0$ an arbitrarily large fixed constant. Fix any sufficiently small positive constant $\kappa$ and put $J=\lfloor\kappa p/U^2\rfloor$. Choose a prime $u$ uniformly in $[U,2U]$. Conditional on $u$, choose $d\equiv1\pmod {P_0}$ uniformly in
$$
 [\lfloor(p-1)/u\rfloor-J,\lfloor(p-1)/u\rfloor].
$$
Here $P_0$ is a fixed product of small primes, chosen below depending only on $\eta$. For every complex $f$ on $P$, eventually
$$
 \mathbb E_{u,d}\frac d p\sum_{r\bmod d}\left|\sum_{x\in P,\;x\equiv r\,(d)} f(x)\right|^2
 \le \frac{|\sum_{x\in P} f(x)|^2}{p}+\eta\sum_{x\in P}|f(x)|^2. \tag{1}
$$
In fact the first term on the right is exactly the contribution of the zero frequency for every $d$.

Write $F(t)=\sum_{x\in P} f(x)e^{2\pi ixt}$. Orthogonality for modulus $d$ makes the left side equal to $p^{-1}\mathbb E\sum_{a=0}^{d-1}|F(a/d)|^2$. Partition the circle into $p$ intervals $I$ of length $1/p$. We have
$$
 \sum_I\sup_I|F|^2\le p\int|F|^2+\int\big|(|F|^2)'\big|\le(1+4\pi)p\sum_x|f(x)|^2
$$
by Cauchy–Schwarz, Parseval and $x<p$. Thus it suffices to prove that each $I$ has probability at most $\eta/(1+4\pi)$ of containing any nonzero fraction $a/d$ with $1\le a<d$. There is at most one such fraction per bin for fixed $d$.

Here are details, including nonrational bin centres and the exclusion of the zero fraction. Write $\xi$ for a bin centre. A fraction in the bin implies $|d\xi-t|\le 1/u$ for some integer $t$ not divisible by $d$ (working modulo one allows an integer translate of $t$). Choose small $\gamma<\eta/(2+8\pi)$, $Q_0=\lceil4/\gamma\rceil$, and $P_0=\prod_{\ell\le Q_0,\;\ell\text{ prime}}\ell$. If no $u$ has more than a $\gamma$ fraction of admissible $d$ giving such a hit we are done. Otherwise, among $n=J/P_0+O(1)$ candidate strides of such a prime, two hits have indices separated by $1\le q\le Q_0$. Set $\theta=\|q P_0\xi\|\le2/u$. When $\theta>0$, in each index class modulo $q$ the phase moves by $\pm\theta$. Counting crossings of the interval of length $2/u$ bounds the total number of hits by
$$
 O(n/u+n\theta+q/(u\theta)+q).
$$
As $n,u\to\infty$ this forces $\theta=O_\gamma(1/(un))$. The same approximation bound is automatic for $\theta=0$. Reduce the nearest rational approximation with original denominator $qP_0$ to $a'/b$. Thus $b\le Q_0P_0$, every prime factor of $b$ divides $P_0$, and the possibly real number $\beta=p(b\xi-a')$ satisfies $|\beta|\ll_\gamma p/(UJ)=O_{\gamma,\kappa}(U)$.

For a hit at any tested $u,d$, set $v=bt-a'd$. The integer $v$ is nonzero: otherwise $b\mid d$ forces $b=1$, then $d\mid t$, which was excluded. From $|p-ud|\le u(J+1)$ we get
$$
 |\beta-uv|\le b+|\beta|\,|p-ud|/p=O_\gamma(1).
$$
Thus the prime $u$ divides a nonzero integer within bounded distance of $\beta$. There are only boundedly many such integers; each is $O_{\gamma,\kappa}(U)$ and hence has at most one prime factor at least $U$ for large $U$. In the rational-approximation case the total fraction of candidate primes is $o(1)$ uniformly in $\xi$, including for exact rationals. Together with the preceding alternative this proves (1).

## Application to each actual column

Choose $\tau>0$ sufficiently small relative to $\varepsilon^2$, take $\eta=\tau$ in (1), then $A_0$ large, $\kappa$ small, and finally $c_\varepsilon$ small, relative to $\tau$ and $A_0$. Write $h=|A|$ and $\lambda=h-p+2$. The first $u$ coordinate blocks of length $k$ in each residue modulo $d$ exist, since $N\ge k(p-1)\ge kud$. Reserve one hit per block. At most $h-ud\le\lambda+u(J+1)$ residues contain a nonsingleton block among these. All sites outside the reserved blocks contribute at most this same number of hits.

Fix a physical column $C$. It has at most $3u$ sites in any one $d$-residue, since its row indices are consecutive, $d\sim p/u$, and $p$ and $d$ are coprime. The dirty residues contribute at most $O(U\lambda+U^2J+U^2)$ hits to $C$. In a clean residue, its $u$ singleton blocks form one run, with a physical-coordinate polynomial of degree at most $5\log k$ and denominator dividing $\lfloor5\log k\rfloor!$. The run has at least $10\log k$ sites by our choice of $A_0$. By reduction modulo $p$, either all $u$ selected points lie in $C$, or at most $5\log k$ of them do. Summed over all $d$ residues, the latter count is $O(p/A_0)$. This uses just the local Newton polynomial from [PolynomialColumn.md](PolynomialColumn.md).

Let $H$ be the row indices of the hits in $C$, restricted to $[0,p)$, losing at most $g=o(\tau p)$ sites. Write $a=|H|/p$. The above estimates show that, up to $O(\tau p)$ exceptions, every hit in $C$ belongs to a full clean fibre of $u$ selected sites in $C$. Counting the squares of these fibre populations gives, for each admitted $d$,
$$
 \frac d p\sum_{r\bmod d}|H\cap(r+d\mathbb Z)|^2\ge (a-O(\tau))p .
$$
Indeed the unrestricted pure fibres each contribute $u^2$ for $u$ hits. Cropping to $[0,p)$ loses at most $2ug$ from their sum of squares. The physical residue is a bijective affine function modulo $d$ of the row residue, and $du/p=1-O(U(J+1)/p)=1-o(1)$. All constants in $O(\tau)$ here can be taken absolute with the stated parameter choices. Applied to $f=1_H$, (1) now gives $a(1-a)\ll\tau$. Taking $\tau$ small and restoring the removed $g$ rows proves the asserted dichotomy.
