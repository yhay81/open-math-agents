# One sparse independence number certifies a dyadic upper bound

Let $r(X)$ be the largest size of a five-term-progression-free subset of $X$. Write $N=2^j$ and $\rho_j=r([N])/N$. At the sparsest scale below, only **one** instance with $N^{3/4+o(1)}$ vertices and $N^{3/4+o(1)}$ edges is needed per $j$. Its exact independence number is an unknown finite quantity.

## A deterministic certificate from sliding windows

Let $b$ divide $N$. Independently select one uniformly random element from each of the consecutive length-$b$ intervals in $[N]$, forming $X$. Let $k\ge2$ be an integer, $M=kb\le N$, and put

$$V=\min\left(N,\ M-1+\left\lfloor\frac{M}{k-1}r(X)\right\rfloor\right).$$

Every outcome satisfies $r([N])\le V$. Indeed, for any progression-free $A\subset[N]$ take $A'=A\cap[1,N-M+1]$. For $0\le t<M$, $(A'+t)\cap X$ is a progression-free subset of $X$. Each length-$M$ interval starting at an element of $A'$ contains at least $k-1$ complete blocks, hence at least $k-1$ selected points. Counting incidences gives $(k-1)|A'|\le M r(X)$. The final $M-1$ positions yield precisely the error in the formula. Any rigorous upper bound for $r(X)$ can replace its exact value in the certificate.

## Uniform upper bound for its typical size

Take $h=h(j)$ with $h/\sqrt j\to\infty$ and $j-h\to\infty$, and put

$$\ell=2^{j-h},\quad b=2^{\lfloor h/4-2\sqrt j\rfloor},\quad q=2^{-h/4+\sqrt j},\quad k=1+\lceil\log j\rceil,\quad S=N\rho_{j-h}.$$

For all large $j$, the five-term hypergraph has a family $\mathcal C$ of independent-set containers with $\log|\mathcal C|=O(qN\log N)$ and $|C|\le(1+o(1/\log j))S$ for all $C$. Here are the details of the prime-grid comparison used to obtain this last assertion. In Morris–Ortega–Rué, a cover is a family of subsets, and every hyperedge contains at least one member. Theorem 3.6 gives fingerprints of size at most $200qN$ and cover weight $\sum_{g\in\mathcal G}q^{|g|}\le q|C|$, with every cover member of size at least two. Discard members larger than five. There are at most $q^{-4}|C|$ remaining members. Uniform counts of coverings per hyperedge are unnecessary. [Definitions §1.4 and Theorem 3.6](https://arxiv.org/html/2607.17746v1#S3.SS2)

Let $t=\lfloor N2^{-\sqrt j}\rfloor$, $P=\lfloor t/\ell\rfloor$. Choose independently a uniform prime $v\in[P/2,P]$ and uniform integer $a\in[0,N-t]$. The grid $a+v[\ell]$ is contained in $[N]$. Conditional on $v$, each $x\in[t,N-t]$ belongs with probability exactly $\ell/(N-t+1)$, since the $\ell$ possible bases $x-iv$ are distinct and admissible. For a pair $x\ne y$, $v$ must divide $|x-y|$ and at most $\ell$ bases work. The number of eligible prime divisors is at most $\log N/\log(P/2)$, whereas $[P/2,P]$ contains $\gg P/\log P$ primes for large $P$. Thus the two-point inclusion probability is $O((\ell/N)(\log N)/P)$. Remove one point of each cover member found in the grid. The affine preimage of the surviving intersection with $C$ is progression-free in $[\ell]$. Taking expectations therefore gives

$$r(\ell)\ge\frac{\ell}{N}\left[|C|-2t-O\left(|C|q^{-4}(\log N)/P\right)\right].$$

The final error coefficient is $O(j2^{-3\sqrt j})$ and Rankin's lower bound gives $S/N\ge\exp(-O(j^{1/3}))$. This proves the container size bound. [The prime-grid argument in §4](https://arxiv.org/html/2607.17746v1#S4) · [Rankin-type lower bound](https://arxiv.org/abs/0811.3057)

For a fixed $C$ the indicators of hitting $C$ in each of the $N/b$ blocks are independent, with sum of their means $|C|/b$. Write $e=1/\log j$. A Chernoff bound followed by a union bound gives, except with probability $\exp(-c e^2 S/b)$, $r(X)\le(1+2e)S/b$. The union cost fits because $bq\le2^{-\sqrt j}$, $S/N\ge\exp(-O(j^{1/3}))$, and $\log|\mathcal C|=O(qN\log N)$. Since $b\le N^{1/4}$ we have $M=o(e S)$ and $M/(k-1)=(1+O(e))b$. Hence

$$\rho_j\le V/N\le (1+O(e))\rho_{j-h}$$

with summably small failure probability, and the same two inequalities hold for $\mathbb EV/N$. The latter follows from $V\le N$ and $N\exp(-ce^2S/b)=o(eS)$. No independence between distinct $j$ is required for the simultaneous almost-sure statement. The stratified sample has $N/b$ vertices exactly. For an alternative certificate without the additive $M-1$, append $k$ further blocks and sample one vertex in each. Then $M r(X)/(k-1)$ bounds $r([N])$ by the same incidence count with $A'=A$. The extra vertices increase the right-hand side by at most $k M/(k-1)=O(M)$.

## What the sparse problem preserves

- If $h=\lfloor j^{2/3}/(\log j)^3\rfloor$, write $D(j)=-\log\rho_j$. It is nondecreasing by partitioning into two halves and $D(j)=O(j^{1/3})$. Each increment contributes to at most $\max_{J\le j\le2J}h$ of the differences $D(j)-D(j-h)$, whose sum is therefore $O(J/(\log J)^3)$. Outside $O(J/(\log J)^2)$ exceptions in $[J,2J]$, $V/r([N])=1+O(1/\log J)$ almost surely for all sufficiently large $J$. Moreover $a(j)=j-h$ advances by zero or one eventually and runs through every sufficiently large integer. If $f_{a(j)}/f_j\to1$, both bounded-factor and ratio-one comparisons of $\rho_j$ with $f_j$ are equivalent to those of $V/N$, almost surely, or $\mathbb EV/N$. For the reverse lower estimate take a successor $v$ with $a(v)=j$.
- Put $a(j)=\lceil j/\log j\rceil$, $h=j-a(j)$, and $E(j)=-\log(V/N)$ or $-\log(\mathbb E V/N)$. Then $D(a(j))-O(1/\log j)\le E(j)\le D(j)$, almost surely eventually in the random case. Both endpoint sequences tend to infinity by Szemerédi's theorem. Since $a$ hits every large integer and $\log a(j)/\log j\to1$, the liminf and limsup of $\log E(j)/\log j$ equal the respective limits of $\log D(j)/\log j$. These bounds also explain why convergence of an exponent need not be assumed. Choosing $h=\lfloor\eta j\rfloor$ instead rescales the corresponding lower endpoints $D(a(j))/j^\beta$ by $(1-\eta)^\beta$ for every fixed $0<\eta<1$, $\beta>0$. Both the liminf and limsup coefficients recover those of $D$ as $\eta\downarrow0$. For an almost-sure recovery it suffices to use any prescribed countable sequence of $\eta$ decreasing to zero.
- At $a(j)=\lceil j/\log j\rceil$ put $p=1/b=N^{-1/4+o(1)}$. A five-term progression with two vertices in the same block has inclusion probability zero. All other progressions have inclusion probability $p^5$. Those with common difference at least $b$ comprise all but $O(Nb)$ of the $\Theta(N^2)$ original edges. Thus the expected number of edges is $\mu=\Theta(N^2)p^5=N^{3/4+o(1)}$. It is also $(1+o(1))\mu$ almost surely along the dyadic sequence. To see this, disjoint edge events have covariance at most zero. Pairs sharing one vertex number $O(N^3)$ and contribute at most $p^9$ each. Distinct pairs sharing at least two vertices number $O(N^2)$, since two specified vertices and their specified positions determine a progression. These contribute at most $p^6$ each. Consequently the variance divided by $\mu^2$ is $O((Np)^{-1}+(N^2p^5)^{-1})$, sufficiently small to sum Chebyshev bounds even with relative tolerance $1/j$. The constraint count and vertex count are both sublinear in the original interval size.

The companion proof treats the random-partition version. [Partition construction](random-dyadic-upper.md)
