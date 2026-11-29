# Covering the steps through one missing column site

Work with a prime $p$ and the ordinary $p$-term progressions on $[0,p(p-1)+s)$. We prove a divisibility statement used in the construction that beats the full-column bound $p+s-1$ for $s\ge C p/\log p$. The perturbation at the boundary of the square in [Korsky, Section 4](https://arxiv.org/html/2606.01780v2#S4) motivates choosing an incomplete column. Here the supplementary points are assigned by divisibility and a matching.

**Lemma.** Fix $0<\delta<1/100$. There is a set $V$ of at most $C_\delta p/\log p$ positive integers, none divisible by $p$, such that every $1\le d<p$ divides an element $v\in V$ with $v/d\le p^{3\delta}$. All elements of $V$ lie below $p^{1+3\delta}$, so their multiplicity modulo $p$ is at most $1+p^{3\delta}$.

Put $B=c_\delta\log p$, with $c_\delta$ a sufficiently small fixed positive constant, and $U=p^\delta/2$. For each prime $q\le B$ include in $L$ the prime power with exponent $\lceil3\log B/\log q\rceil$. The Chebyshev estimates give $\log L\le3\pi(B)\log B+\sum_{q\le B}\log q\le C B$, hence $L\le p^\delta$. Write $b=d/\gcd(d,L)$. The number of $d$ for which $b$ has a prime factor $q\le B$ is at most $p\pi(B)/B^3=O(p/B^2)$, since $d$ must then be divisible by a power of $q$ strictly exceeding $B^3$. Cover each of these $d$ by $v=d$.

For all remaining $d$, the integer $b$ is $B$-rough. Divide the primes from $B$ to $U$ into dyadic bands $[T,2T)$ with left endpoints $T=2^iB$. Within each band partition all primes into arbitrary disjoint bins of at most $\lfloor\delta\log p/\log(2T)\rfloor$ primes, filling all bins except possibly the last. This integer is positive since $2T\le2U=p^\delta$. Every bin product is at most $p^\delta$. The number of bins in each band is $O_\delta(1+T/\log p)=O_\delta(T/\log p)$ by the Chebyshev upper estimate and $T\ge c_\delta\log p$. A truncated last band costs no more.

If $b$ has at least two prime factors up to $U$, counted with multiplicity, let the two smallest be $q_1,q_2$ with band endpoints $T_1\le T_2$, and write $b=a q_1q_2$. All prime factors of $a$ are at least $T_2$. Use one seed
$$
 v=aL\prod_{q\in J_1}q\prod_{q\in J_2}q
$$
for each $a$ and each pair of bins $J_1,J_2$ hosting such steps. If $J_1=J_2$, the bin product is squared, which covers a repeated least prime. Since $d=b\gcd(d,L)$, it divides $v$ and $v/d\le p^{3\delta}$.

For $a\ge T_2$, the number of choices of $a$ for the fixed pair of bands is $O(p/(T_1T_2\log T_2))$. Indeed $a\le X=p/(T_1T_2)$, and the elementary upper-bound sieve gives $\#\{a\le X:P^-(a)\ge z\}\ll X/\log z$ for $2\le z\le X$. Multiplying by the two bin counts and summing gives
$$
 O_\delta\!\left(\frac p{(\log p)^2}\sum_{T_2}\frac{\#\{T_1:T_1\le T_2\}}{\log T_2}\right)
 =O_\delta(p/\log p).
$$
For $a=1$ the total extra number of bin pairs is $O_\delta((\sum_T T/\log p)^2)=O_\delta(p^{2\delta})$. There is no $1<a<T_2$ with all prime factors at least $T_2$.

If $b$ has exactly one small prime factor $q_1$, write $b=a q_1$ with $a$ either $1$ or $U$-rough. For a fixed band $T$ the number of $a$ is $O(1+p/(T\log U))$. Use seeds $aL\prod_{q\in J}q$. Summing $O_\delta((1+p/(T\log U))T/\log p)$ over $O(\log p)$ bands again gives $O_\delta(p/\log p)$. If $b$ has no small factor, it is $1$ or $U$-rough. There are $O(p/\log U)$ choices, and $v=bL$ alone covers all its steps. Retain just the seeds used by some $d<p$, merging identical integers. Their sizes and multiplicities have the claimed bounds.

For completeness, the sieve bound used here follows from the elementary Selberg-square calculation at the end of [the initial-strip note](README.md). Apply it to $[1,X]$ with sieve cutoff $w=\lfloor\min(z/2,X^{1/8})\rfloor$ instead of $X^{1/8}$. It bounds the count by $O(X/\log(2w)+w^4)$ for $w\ge2$. Since $z\le X$, $\log(2w)\gg\log z$, and $w^4\le\sqrt X$. The remaining bounded ranges follow by increasing the absolute constant.

In the centered-column construction each seed uses one pair of distinct mandatory residues symmetric around the column. Its assigned multiplier is chosen at most $(p-1)/(2p^{3\delta})$. The longer side of a progression containing the missing site has at least $(p-1)/2$ steps, so either the positive or the negative multiple of its seed hits it. The full derivation, including existence of the residue matching, is in the companion construction. This lemma provides the $O(p/\log p)$ step count; the prime-step argument forces $\Omega(p/\log p)$ external sites to compensate a single missing site in this model.
