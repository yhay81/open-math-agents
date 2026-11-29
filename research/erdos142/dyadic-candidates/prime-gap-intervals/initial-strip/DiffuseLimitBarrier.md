# A singular continuous model for the moving-window constraints

Fix an integer $g\ge0$. There is a probability measure $\mu=dx\,\mu_x$ on $\mathbb T^2$ with the following properties. Its horizontal marginal is Haar. It satisfies all the folding identities and fixed-residue moving-window equations of [LimitGraphs.md](LimitGraphs.md) simultaneously for all sequences of primes $p\to\infty$, with $k=p+g$. Each conditional measure $\mu_x$ is singular continuous. For **every** integer slope $m$ the marginal of $y-mx$ has a finite trigonometric-polynomial density. Thus the diffuse alternative in [LimitAtoms.md](LimitAtoms.md) can be singular even when every individual affine projection has a smooth density. This is a model for the limiting equations only. Existence of an approximating sequence of actual progression transversals is open.

## Frequencies with simultaneous congruences

We choose positive vertical frequencies $\ell_1,\ell_2,\ldots$ and associated integers $n'_j$. For each nonzero finite signed digit vector $\epsilon_i\in\{-1,0,1\}$ write $L=\sum\epsilon_i\ell_i$ and $N'=\sum\epsilon_i n'_i$. We ensure
$$ L\ne0,\qquad L^2\mid N',\qquad N'/L>0.$$
We also require $N'/L\ge j$ when $j$ is the highest nonzero position. Inductively the old vertical signed sums $a$ are distinct integers, with corresponding sums $u_a$ of the $n'_i$. Include $a=u_a=0$. Choose $\ell_j>10(1+\sum_{i<j}\ell_i)$ divisible by every nonzero difference between two old sums. Choose $n'_j$ satisfying, for every old sum $a$,
$$
 n'_j\equiv -u_a\pmod{(\ell_j+a)^2}.
$$
The generalized Chinese remainder criterion holds. For $a\ne b$, any common divisor of $\ell_j+a$ and $\ell_j+b$ divides $a-b$, thus divides $\ell_j$, and divides both $a,b$. Its square divides $u_a,u_b$ by induction, including the zero case. The simultaneous congruences therefore have arbitrarily large positive solutions. Taking $n'_j$ large makes $(n'_j+u_a)/(\ell_j+a)\ge j$ for every $a$. Reversing every sign handles top digit $-1$. Finally set $n_j=n'_j-g\ell_j$.

Write $e(x)=\exp(2\pi ix)$. On each vertical circle take the weak limit of
$$
 \prod_{j=1}^s\left(1+\tfrac12\cos(2\pi(n_j x-\ell_j y))\right)dy .
$$
Lacunarity gives unique representation of any attained signed vertical frequency, even on passing to larger $s$. In fact the size of a signed sum with top index $j$ is at least $\ell_j-\sum_{i<j}\ell_i$. Thus all Fourier coefficients stabilize, the zero coefficient is one, and these nonnegative measures converge to a probability $\mu_x$ for every $x$. The coefficient $F_L(x)=\int e(Ly)d\mu_x(y)$ is zero at all unattained nonzero integers $L$, and otherwise equals
$$
 (1/4)^{\#\{i:\epsilon_i\ne0\}}e((N'-gL)x).
$$
These measurable coefficients define the joint kernel. The horizontal frequency divided by $L$ is $m=N'/L-g$, with $m\ge-g$ and $m+g$ divisible by $L$. Each $F_L$ is $1/|L|$-periodic. For any fixed slope $m$, only finitely many nonempty digit choices have $N'/L=m+g$ by the growing lower bound on the highest occupied index. The claimed affine marginals are therefore trigonometric polynomials.

For a window with fixed $b\ge2$, $h\ne0$, $r\equiv k\pmod b$, use $L=hb$. In (1) of [LimitGraphs.md](LimitGraphs.md) the integrand, when nonzero, is a single character of horizontal frequency $L(r+m)$. It has integral zero on every interval of length $1/b$ unless $r+m=0$. This would require $b\mid k+m=p+(g+m)$, impossible for eventually large primes since $b\mid L\mid(g+m)$. At $b=1$ and $r\ge g+1$ we have $r+m>0$, so that equation also holds. More generally take rational window proportion $a/b\in(0,1)$ in lowest terms, $d=(ak-r)/b$ with $r\equiv ak\pmod b$, and a fixed test character of index $ah$. Its limiting equation uses the interval length $a/b$, vertical frequency $hb$, and horizontal test frequency $hbr/a$. The character integrates to zero there unless $r+am=0$, again impossible since $(a,b)=1$. These verifications are for fixed Fourier tests admitting the indicated macroscopic limit.

## Each vertical law is singular and atomless

For fixed $x$, put $C_j(y)=\cos(2\pi(n_j x-\ell_j y))$. Under Haar measure on $y$ these random variables have mean zero and distinct ones are uncorrelated. Under $\mu_x$ each has mean $1/4$ and distinct ones have product expectation $1/16$ by their two signed frequencies. Thus the average through $J$ has variance at most $1/J$ under either law. Along $J=2^r$, Chebyshev's inequality and Borel–Cantelli give almost sure limits zero for Haar and $1/4$ for $\mu_x$. The laws are mutually singular.

For the atomless conclusion, the sum of squared moduli of the Fourier coefficients supported on the first $j$ digits is exactly $(1+2/16)^j$. If $j$ is the largest possible top index for a frequency of magnitude at most $H$, then $H\ge\ell_j-\sum_{i<j}\ell_i$, which grows at least geometrically by factor ten. Consequently the mean square of the Fourier coefficients through $[-H,H]$ tends to zero. To see directly that this excludes atoms, the mean square equals the integral against two independent draws of the normalized symmetric Dirichlet kernel at their difference. The kernel is bounded by one, equal to one at zero, and tends to zero at every fixed nonzero point. Dominated convergence gives the sum of squared atomic masses as the limit. This proves the stated singular continuity for every $x$.
