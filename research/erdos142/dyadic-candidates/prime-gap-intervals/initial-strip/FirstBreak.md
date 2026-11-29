# The scale of the first plateau break for large prime gaps

Let $k=p+g$ with $p$ the largest prime at most $k$, $g\ge1$, and put $w=\log p$. Write $s_*(k)$ for the least positive $s\le p$ such that
$$
 f(p(k-1)+s,k)<k+s-3 .
$$
For every sufficiently large $k$,
$$
 c\min\!\left(\frac{p}{w^3},\frac{p}{gw}\right)
 \le s_*(k)\le C\frac{p}{gw}
$$
with absolute constants. In particular, whenever $g\ge(\log p)^2$, the first remainder at which the extremal construction breaks has order $p/(g\log p)$. These assertions concern all actual gaps satisfying the conditions, without an infinitude assumption. Throughout the lower range the full classification in [the exact plateau theorem](LongPlateau.md) also holds.

The upper bound for $g\ge2$ is proved in [CompositeBreak.md](CompositeBreak.md) by simultaneous divisor and residue matching. For $g=1$ use the same three omitted sites and simply repair all $d<p$ via the seeds, including $d=p-1$; all the estimates in the large-$D$ Hall bound then apply with $D=p-1$. The full construction of $k+s-3$ holes by extending the $s=1$ example shows that strict inequality is the only way the plateau can fail.

## Concentration without a gap penalty

Let $1\le s\le c\min(p/w^3,p/(gw))$, $N=p(k-1)+s$, and let $A$ be a hitting set of size $h\le k+s-3$. By the Baker–Harman–Pintz prime-gap bound, $g=O(p^{0.525})$, hence $p\sim k$ and $g=o(p/w^3)$. In particular $\lambda=h-p+2\le g+s\le 2c p/w^3$ for sufficiently large $p$. [Baker, Harman and Pintz, Theorem 1](https://doi.org/10.1112/plms/83.3.532)

Apply the polynomial-coordinate transfer with exactly the *prime* parameters from [PolynomialColumn.md](PolynomialColumn.md): $R\asymp w$, $T\asymp p/(Kw^2)$, $R_0\asymp Kw^2$. The proof through the single-column concentration uses $k<2p$, $N\ge k(p-1)$, $N\le pk$, $\lambda=o(T)$ and $\sqrt k=o(T)$. These all hold here. For $e>p$, the required exclusion is still valid because its prime factor satisfies $R_0<q\le\sqrt k$ and the class capacity is at most $\lambda+p/q+q<T/2$. There is therefore a column $C$ with outside mass $B=|A\setminus C|\ll K w^2\lambda+p/(Kw)$. Choose $K$ large and then $c$ small to have $B<p/(160w)$. The implied constant and parameters here do not depend on $g$.

## Recovering the budget from the distances of missing sites

The ambient column $C$ has $k$ or $k-1$ sites. For a missing site $x$ in it, let $t$ be the smaller number of column sites strictly below it or strictly above it. Each physical side of $x$ then has room for at least $tp$ steps of size one. If $t\ge1$, set $v=p\min(1,t/g)$, and for every prime $v/4\le\ell\le v/3$, put $g$ steps of size $\ell$ toward the shorter side of $x$ and $p-1$ toward its longer side. The short side fits since $g\ell\le tp/3$; the longer side fits since $(p-1)\ell\le p^2/3\le(N-1)/2$. Depending on orientation, the index of $x$ is $g$ or $p-1$. Both occur only once modulo $p$ among the $k$ terms, so this progression has no second site of $C$.

Uniformly $v\ge p/g\gg p^{0.475}$, so the prime number theorem gives at least $v/(20w)$ possible primes. Each off-column hit $y$ accounts for at most four of them: their product must divide $0<|y-x|<N\le 2p^2$, whereas the product of five primes at least $p/(4g)$ exceeds $2p^2$ for large $p$. Consequently
$$
 B\ge \frac{p}{80w}\min(1,t/g).
$$
The preliminary concentration excludes $t\ge g$. Every missing site, including an endpoint with $t=0$, is therefore at distance at most $80gwB/p$ in column-row units from one of the extremities. The number $m$ of missing sites satisfies $m\le2+160gwB/p$.

Now use the actual budget. Since $|C|\ge k-1$ and $h\le k+s-3$,
$$
 B=h-(|C|-m)\le s-2+m\le s+(160gw/p)B.
$$
Here $gw/p=o(1)$, hence $B\le2s$. If $c<1/2000$, then $B<p/(80gw)$, so the same prime-step lower bound forbids even one missing interior site ($t\ge1$).

Counting the interior sites and the other mandatory columns gives $h\ge k+s-3$, as usual. At equality both endpoints are absent and the main column is unique. If it were nonmandatory, its two outward margins at the endpoints would sum to $p+s-1$; one is at least $p/2$. Using all primes in $[p/(8g),p/(6g)]$ at this absent endpoint fits the same two sides, yields at least $p/(40gw)$ prime choices and again permits at most four per outside hit. This contradicts $B\le2s$. Thus the main column is mandatory, with exactly one site in every other mandatory column; for $s\le g$ all such choices work and give $s k^{s-1}$ distinct minima.

A subsequent estimate for missing row residues improves the lower bound to c min(p/(log p)²,p/(g log p)); hence g≥log p suffices for matching order. For g=0 the prime plateau extends at least to c p/(log p)². [Spectral averaging argument](ResidueBootstrap.md)
