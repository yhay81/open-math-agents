# An adjacent jump of matched power-law order

A linear estimate near the prime rectangle boundary now gives Ω(√N/(log N)²) even for the selected index. The choice uses only N and the prime threshold with a sufficiently small absolute factor. [Refined selection proof](../initial-strip/ResidueBootstrap.md)

The polynomial-coordinate bound improves the larger jump to Ω(√N/(log N)²), with the same upper bound (1+o(1))√N. Selection from the two candidates using the prime and interval length gives Ω(√N/(log N)⁴) with an absolute threshold constant. [New proof](../initial-strip/PolynomialRectangle.md)

Fix a large interval length $N$, and let $P(t)$ denote the largest prime at most $t$. Let $K$ be the least integer with $P(K)(K-1)\ge N$. Write $k=K-2$. The rectangle bound implies that one of the two adjacent increments $r_{k+1}(N)-r_k(N)$ and $r_{k+2}(N)-r_{k+1}(N)$ is at least
\[
 (1/2-o(1))\sqrt N\,\exp[-3\sqrt{2\log N}].
\]
There is also a rule based just on primes and $N$ that chooses a specific index among these two and yields a bound with 9 in place of 3 and $1/16$ in place of $1/2$. [Proof of the lower estimates and index rule](README.md)

Both adjacent increments are at most $(1+o(1))\sqrt N$. Indeed let $p=P(k)$. We have $p\sim k\sim\sqrt N$ and $N/(k-1)<2p$. To hit progressions whose step is not a multiple of $p$, delete a least frequent residue class modulo $p$. Its cardinality is $\lfloor N/p\rfloor$. The only remaining common difference is $p$. In each residue class, its ordered sites number at most $\lceil N/p\rceil<2k$ once $N$ is large. All its runs of $k$ successive sites share a site if any such runs exist. Delete one such site per residue when necessary. Thus the minimum number of holes at length $k$ is at most $\lfloor N/p\rfloor+p$. At length $K$, disjoint consecutive blocks require at least $\lfloor N/K\rfloor$ holes. The difference is at most $p+\lfloor N/p\rfloor-\lfloor N/K\rfloor=(1+o(1))\sqrt N$. Monotonicity in the progression length bounds each of the two increments by this same number.

Consequently the logarithm of the larger of the two jumps divided by $\log N$ tends to **one half**. The same limit holds for the explicitly selected index. On every sufficiently large dyadic interval the upper and lower estimates thus determine the power of $N$ in this change of the extremal number. The leading multiplicative factor is open.

As a finite illustration, $N=128$ has $K=13$ and $r_{13}(128)-r_{12}(128)=119-113=6$. [Independent finite verification](../../ordinary-twelve/README.md)
