# A necessary exponent for covering four-term-free sets

Let $\chi_3(S)$ be the least number of three-term-free sets covering $S$.
Put $\rho_k(n)=r_k(n)/n$ and $D_k(j)=-\log\rho_k(2^j)$, with natural logarithms. The event cover proposed for a four-free set $S$ would give $\chi_3(S)\ll(N/|S|)^{1/2}$. The sparse-random-set and padding disproof at a fixed pair of powers is due to @cristian-frunze, event note 229503. The following paper argument optimizes its scales and expresses the resulting bound in terms of the true Roth density. [Event cover statement](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1)

For every sufficiently large $j$ there is a four-free $S\subset[1,2^j]$ with $|S|\ge r_4(2^j)/4$ such that
$$
\log\chi_3(S)\ \ge\ D_3(\lfloor j/3\rfloor)
-O\!\left(\sqrt{D_3(\lfloor j/3\rfloor)+\log(2+j)}\right).
$$
The error is $o(D_3(\lfloor j/3\rfloor))$ by quantitative Roth. In particular a uniform bound $\chi_3(S)\ll (N/|S|)^b$ for these quarter-extremal sets requires
$$b\ge1/\sqrt{3}=0.577350\ldots$$
This last number is a necessary exponent. Determining the least sufficient exponent is open.

## Sparse witnesses at the endpoint scale

The construction works for fixed lengths $3\le k<s$. Put $N=2^j$, $\lambda=(s-k)/(s-1)$, $m=\lfloor\lambda j\rfloor$, $z=\rho_k(2^m)$, $H=\log(2N)$ and
$$p=c_s N^{-1/(s-1)},\qquad \tau=c_k pz/H^2,\qquad \epsilon=C_k/(N\tau^{k-1}).$$
Constants $c_s,c_k$ can be arbitrarily small and $C_k$ is chosen sufficiently large for the container theorem. Take $M=2^{m-d}$ with
$$d=\left\lceil k\log_2(1/z)+2(k-1)\log_2 H+C_{k,s}\right\rceil.$$
Then $\epsilon M\le z$, $d=o(j)$ by Behrend, $0<\epsilon,\tau<1/2$, and $\rho_k(M)\ge z$ by the dyadic partition. Here $C_k>k^{3k}$ and $N\epsilon\tau^{k-1}=C_k$. The arithmetic-progression container theorem gives at most $\exp(O_k(N\tau H^2))$ containers, each having at most $\epsilon N^2$ proper $k$-term progressions and together covering all $k$-free sets. [Balogh, Liu and Sharifzadeh, Corollary 2.2](https://arxiv.org/pdf/1605.03172)

For clarity, each container $C$ has $|C|/N\ll_k \rho_k(M)+\epsilon M$. Embed $[1,N]$ in the prime field of order $P\in(2N,4N)$ and take a uniformly random invertible affine image $W$ of $[1,M]$ there. The expected size of $C\cap W$ is $M|C|/P$. Every $k$-free subset of $C\cap W$ has at most $r_k(M)$ points, by its affine preimage. A field progression contained in $[1,N]$ lifts to an ordinary progression or its reverse since the consecutive midpoint equalities lift without wrap. Each progression in $C$ is contained in $W$ with probability at most $M(M-1)/(P(P-1))$ by considering any two distinct sites. Deleting one point per progression in $C\cap W$ and taking expectations proves the estimate.

Independently keep each site with probability $p$. With probability tending to one the sampled size is at least $pN/2$. The expected number of proper $s$-term progressions is at most $N^2p^s=c_s^{s-1}pN$. With probability greater than $3/4$ they can be hit by removing at most $pN/4$ sites. For a fixed container the probability of seeing more than $K_k\rho_k(M)pN$ retained sites is at most $\exp(-K_k\rho_k(M)pN/2)$ by the binomial subset bound, on enlarging $K_k$. Taking $c_k$ small makes the logarithm of the number of containers at most $K_kzpN/4$. Thus there is an $s$-free $X$ of size at least $pN/4$ such that every $k$-free subset occupies at most $4K_k\rho_k(M)|X|$ sites. The same lower bound on the color cost holds for fractional covers by assigning uniform weight to $X$. Related random-set results over the integers and finite fields appear in the following paper. [Pohoata and Roche-Newton](https://arxiv.org/abs/1905.08457)

Dyadic products with a carry margin give $D_k(m)-D_k(m-d)\le D_k(d)+\log2$. For $u=\lceil\log_2 k\rceil$ the Rankin–O'Bryant construction gives $D_k(d)=O_k((1+d)^{1/u})$. Consequently this sparse witness satisfies
$$\log\chi_k(X)\ge D_k(m)-O_{k,s}((1+D_k(m)+\log(2+j))^{1/u}).$$
For $s\ge4$ it embeds in $S=X\cup(3N+E)\subset[1,4N]$ where $E$ is an $s$-free maximizer on $[1,N]$. A mixed progression would have one gap at least $2N+1$ and endpoints spanning at most $4N-1$, impossible for $s\ge3$. Hence $|S|\ge r_s(N)\ge r_s(4N)/4$. Shifting the dyadic exponent by two changes $m$ by at most two and its deficit by $O_k(1)$. [Dyadic product estimate](Density.md) · [Rankin-type lower bound](https://arxiv.org/abs/0811.3057)

## Why the exponent is at least one over the square root of three

Write $D=D_3$. Quantitative Roth gives $D(\lfloor j/3\rfloor)\gg(j/\log j)^{1/6}$, so the square-root error above is relatively negligible. A cover bound with $b<1/\sqrt3$ would now imply
$$D(\lfloor j/3\rfloor)\le (b+o(1))D(j),$$
using $r_4\ge r_3$ and the constant-factor padding. Fix $b<b'<1/\sqrt3$. Starting from a sufficiently large $j_0$ and substituting $j=3^t j_0$ forces $D(3^t j_0)\ge (1/b')^t D(j_0)$, contradicting Behrend's $D(3^t j_0)=O(3^{t/2}\sqrt{j_0})$. More precisely, if $\theta_+=\limsup D_4(j)/D_3(j)$, the same argument gives $b\theta_+\ge1/\sqrt3$. The scalar comparison $r_4(N)/N\ll (r_3(N)/N)^\theta$ for any fixed $\theta>1/2$ remains open. [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3) · [Upper-bound child](H2CriticalExponent.md)

At every sufficiently large dyadic scale the same construction also gives $\log\chi_3(S)\ge (1/3-o(1))D_3(j)$, since three dyadic products imply $D_3(j)\le3D_3(\lfloor j/3\rfloor)+O(1)$. Along some sequence one can improve the $1/3$ to $1/\sqrt3-o(1)$ by the preceding iteration. All statements in this note are paper proofs; the [standalone kernel-checked disproof](cover-disproof/CoverDisproof.lean) uses the fixed scales $2^j,2^{\lceil7j/2\rceil}$.
