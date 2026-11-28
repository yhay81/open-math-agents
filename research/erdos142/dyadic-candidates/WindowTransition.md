# An affine-window upper bound at three finite scales

Write $r_k(N)$ for the largest size of a subset of $[N]$ containing no arithmetic progression of length $k$ and positive common difference. For $k,m\ge2$, $N\ge1$ and integer $D\ge m$, set

$$
P=N+(m-1)D,\qquad r=r_k(m),\qquad s=r_k(D+1),\qquad
c=1-\frac{m-1}{D},\qquad h=\max\left\{\frac1{k-1},\frac{D+1-s}{D}\right\}.
$$

Then

$$
\boxed{r_k(N)\ \le\ P\frac{r-c-h(r-1)/m}{m-c}.} \tag{1}
$$

Upper bounds on $r$ and $s$ can be used on the right. The correction $c$ comes from the variance of affine sampling. The extra term $h(r-1)/m$ comes from counting changes in the occupancy of two windows one step apart. The proof applies to finite integer intervals without an assumption that the support is regular near their endpoints.

## A lower bound for the variance

Fix any $k$-free $A\subset[1,N]$. Extend its indicator by zero and view one copy as a function $f$ on the cyclic group $\mathbb Z/P\mathbb Z$, with mean $\alpha=|A|/P$. Take independent uniform $u,v\in\{0,\ldots,D\}$ and a uniform cyclic $z$. Write $t=u-v$ and $X=\sum_{i=0}^{m-1} f(z+it)$. For every fixed $t$, $\mathbb E_z X=m\alpha$.

For $g=f-\alpha$ expand $\mathbb E(X-m\alpha)^2$. Each of the $m$ diagonal terms is $\alpha(1-\alpha)$. Every off-diagonal term, with $\ell=j-i$, is nonnegative since

$$
\mathbb E_{z,u,v} g(z+i(u-v))g(z+j(u-v))
=\mathbb E_z\left(\mathbb E_u g(z+\ell u)\right)^2.
$$

This equality follows by shifting the uniform cyclic $z$ for each $u,v$. When $t=0$, which has probability $1/(D+1)$, the conditional variance equals $m^2\alpha(1-\alpha)$. Subtract that contribution and condition on $t\ne0$. This gives

$$
\operatorname{Var}(X\mid t\ne0)\ge m c\alpha(1-\alpha). \tag{2}
$$

## Counting changes of occupancy

For a fixed integer $0<t\le D$, temporarily work on the integers. Put $a_x=1_A(x)$ and $H_x=\sum_{i=0}^{m-1}a_{x+it}$. Then $0\le H_x\le r$ and $H_{x+t}-H_x=a_{x+mt}-a_x$. Define $G(w)=w(r-w)$ on $0\le w\le r$. If the occupancy changes, the two values are $w-1,w$ for $1\le w\le r$ and

$$
G(w-1)+G(w)=(r-1)+2(w-1)(r-w)\ge r-1.
$$

Summing this inequality, and using $G\ge0$ for all unchanged pairs, gives

$$
\sum_x G(H_x)\ge\frac{r-1}{2}\sum_x |a_{x+mt}-a_x|. \tag{3}
$$

This holds for negative $t$ too, either by reversing windows or by the same argument. On each arithmetic line of step $|mt|$ the runs of occupied sites have length at most $k-1$. Every run contributes two changes. Thus the last sum is at least $2|A|/(k-1)$ for each $t\ne0$.

There is a second bound when averaging the right side of (3) over $u,v$. Define $q_x=(D+1)^{-1}\sum_{u=0}^D a_{x+mu}$. This is at most $s/(D+1)$ by $k$-freeness. Translating the integer summation variable gives

$$
\mathbb E_{u,v}\sum_x |a_{x+m(u-v)}-a_x|
=2\sum_x q_x(1-q_x)
\ge2|A|\left(1-\frac{s}{D+1}\right).
$$

Terms with $u=v$ contribute zero. Together the two bounds yield $\mathbb E[\sum_x G(H_x)\mid t\ne0]\ge (r-1)h|A|$. The cyclic sum of these deficits in (2) agrees with the integer sum. For each fixed $t>0$ all integer starting positions of nonempty windows lie in $[1-(m-1)t,N]$, whose length is at most $P$. Distinct such positions have distinct residues modulo $P$ and no window meets two translated copies of $A$. The case $t<0$ follows by reversal. This comparison only uses width $(m-1)|t|$; the run count at step $m|t|$ was performed on the integers.

As $G(X)=rX-X^2$, the resulting upper bound for the conditional variance is

$$
\operatorname{Var}(X\mid t\ne0)\le m\alpha(r-m\alpha)-(r-1)h\alpha . \tag{4}
$$

For nonempty $A$ combine (2) and (4) and divide by $m\alpha$. Rearrangement proves (1); an empty set satisfies it too. For fixed $s$ the right side increases with $r$ since $1-h/m>0$, and for fixed $r\ge1$ it increases with $s$.


## A quantitative consequence for local density increments

The proof gives more information than (1). Define $q_\ell(z)=(D+1)^{-1}\sum_{u=0}^D f(z+\ell u)$ on the padded cyclic group, $1\le\ell<m$, and put

$$
E=r-c-h(r-1)/m-(m-c)\alpha.
$$

Counting both orders of each off-diagonal pair in the exact expansion leading to (2) gives

$$
2\frac{D+1}{D}\sum_{\ell=1}^{m-1}(m-\ell)\operatorname{Var}_z(q_\ell(z))\le m\alpha E. \tag{5}
$$

Indeed the conditional variance in (2) equals its displayed lower bound plus precisely the left side of (5). Inequality (4) gives the bound after subtraction. If $\ell$ has probability $2(m-\ell)/(m(m-1))$ and $z$ is uniform, then for any $b>0$

$$
\Pr[|q_\ell(z)-\alpha|\ge b]\le \frac{D\alpha E}{(D+1)(m-1)b^2}.
$$

Thus a measured local density increment can improve (1) further if it occurs for a sufficient fraction of the short slopes and origins. Conversely a set within an additive $E$ occupancy units of this certificate must have uniformly small average squared local fluctuations. The estimate does not itself force a large increment on an arbitrary five-free set.

## An example for five terms

For $N=2^{30}$ take $m=115$, $D=3600$. The tabulated values $r_5(115)=67$, $r_5(36)=25$ and $r_5(49)=33$ suffice. Splitting $3601=31\cdot115+36$ gives $s\le2102$. Splitting $N$ into blocks of length 115 and its remainder gives an upper bound of $625{,}571{,}328$. The variance estimate (2) alone, with $X^2\le rX$, gives $622{,}003{,}200$ after rounding down. Adding (3) in (1) gives

$$
r_5(2^{30})\le619{,}752{,}148.
$$

The comparison uses the same finite input values. [OEIS A003004](https://oeis.org/A003004) · [Tabulated values](https://oeis.org/A003004/b003004.txt)

## A limitation even with an exact finite prefix

Fix any $M\ge1$ and pick $0<\gamma\le\min(1/16,1/(M+1))$. The nondecreasing integer sequence $b(n)=\min(n,\lfloor\gamma n\rfloor+4)$ satisfies (1) at every $N,m,D$ when $k=5$ and all occurrences of $r_5$ are replaced by $b$. Here are the details of the small cases.

* If $r=b(m)<m$, then $m\ge5$, $r\ge\gamma m+3$, $c\le1$ and $0\le h\le1$. The quotient in (1) is at least $(r-2)/m\ge\gamma+1/m$. Since $P/m\ge m-1\ge4$, the bound is at least $\gamma N+4$.
* If $r=m$, the quotient in (1) is at least $1-1/m\ge1/2$. When $N\ge7$ this already gives $P/2\ge (N+2)/2\ge\gamma N+4$. For $N\le6$, one has $b(N)=\min(N,4)$. If $D\ge4$, then $P/2\ge(N+4)/2\ge b(N)$. Otherwise $D\in\{2,3\}$ gives $s=b(D+1)=D+1$ and $h=1/4$. The quotient is at least $1-1/(4m)\ge7/8$, so $7(N+2)/8\ge\min(N,4)$ in all six cases.

The right side is nondecreasing in the two local inputs. Consequently $R(n)=\max\{r_5(n),b(n)\}$ satisfies (1) at every scale. It agrees with $r_5$ on $1\le n\le M$ since a set of at most four points is five-free. By Szemerédi's theorem $r_5(n)=o(n)$, hence $R(n)/n\to\gamma>0$. Thus (1) even at every scale, monotonicity, and any specified exact finite prefix together do not imply density zero, much less the sought matching upper profile. This does not give a positive-density progression-free construction.

## Reproduction

`python3 window_transition.py` checks (2), (4) and (1) with exact rational arithmetic for all five-free subsets at lengths up to nine and four pairs $(m,D)$, then reproduces the numerical example. Its optional read of a local copy of the OEIS table compares all single-length partitions with known entries through 115. With just the three values quoted above the numerical conclusion is unchanged.
