# Reading the extremal density from a single sparse layer

Fix $k\ge3$. For integers $1\le m\le N$, let $F_m(N)$ count the $m$-element subsets of $[N]$ with no nonconstant $k$-term progression. When this count is positive, define $s_m(N)\ge m$ by
\[
\binom{s_m(N)}{m}=F_m(N).
\]
The binomial on the left is the usual falling product for a real upper argument. A value $s_m=100$ would mean that the number of free $m$-sets equals the number of unrestricted $m$-subsets of 100 sites. Taking every $m$-subset of a maximum free set proves $r_k(N)\le s_m(N)$. Also $s_{m+1}(N)\le s_m(N)$ whenever the two layers exist, by the Lovász shadow bound applied to the $(m+1)$-sets. [Keevash, Shadows and intersections](https://arxiv.org/abs/0806.2023)

The density estimated by a sparse layer belongs to an explicit **smaller** interval. Put
\[
 T=m^{k-1}/N^{k-2},\quad j=\lceil\log_2 T\rceil,\quad
 D(j)=\log\!\big(2^j/r_k(2^j)\big),\quad u=\lceil\log_2 k\rceil.
\]
Given fixed $\varepsilon>0$, let $T\to\infty$ with $T\le N^{1-\varepsilon}$. Then the layer exists and
\[
 D(j)-O_k\!\left(1+(\log(2+D(j)))^{1/u}\right)
 \le \log\!\left(\frac{N}{s_m(N)}\right)
 \le D(j)+O_k\!\left(1+D(j)^{1/u}\right).                    \tag{1}
\]
The thresholds in $N$ may depend on $\varepsilon$. In particular, the quotient of the two positive logarithmic deficits tends to one on **all** such lengths, including for three and four terms. Taking any real target $T$ and replacing $2^j$ by $\lfloor T\rfloor$ changes the deficit by at most an absolute constant. The comparison follows from monotonicity of the rank and partition into at most two intervals.

For a prescribed dyadic target $2^j$, one can use $N=2^{kj}$ and $m=2^{(k-1)j}$. This gives *exactly* $T=2^j$ with integer parameters. Both sides of (1) therefore concern computable finite counts. The upper and lower bounds agree to leading order for the logarithmic density deficit. Determining its size as an elementary function of $j$ remains open. The sparse-layer count may itself be expensive.

For three terms the error relative to the logarithmic deficit is at most O(j^(−1/24)) using the merged Kelley–Meka formalization. A separate progression-count comparison gives an additive O(1) at every dyadic target. [Details and published refinements](FewProgressions.md)

## Two inputs

Write $\rho_i=r_k(2^i)/2^i$. Splitting in half makes $D(i)$ nondecreasing. The no-carry product $r_k(2^{i+h})\ge r_k(2^i)r_k(2^{h-1})$, for $h\ge1$, and the Rankin–O'Bryant lower bound give
\[
 0\le D(i+h)-D(i)\le \log 2+D(h-1)\le C_k(1+h^{1/u}).          \tag{2}
\]
This remains valid at $i=0$. To see the product, insert a separating binary digit between two free digit blocks. In any progression every second difference of the low digits is divisible by their radix and has absolute value less than that radix. All digit projections are therefore ordinary progressions, forcing them to be constant. In particular $D(j)=o(j)$, and $D(j)\to\infty$ by Szemerédi. [O'Bryant, Sets of integers that do not contain long arithmetic progressions](https://arxiv.org/abs/0811.3057)

The Campos–Samotij container theorem assigns each free $I$ an identifying subset $S\subseteq I$ of at most $8k^2qN$ elements and a container $C=C(S)$ containing $I$. Inside $C$, a family of sets with sizes between two and $k$ covers every progression, and its $q$-weight is at most $q|C|$. Members larger than $k$ can be discarded. Thus the cover contains at most $q^{1-k}|C|$ sets. This theorem applies whenever $0<q\le1/(8k^2)$. [Morris, Ortega and Rué, Theorem 3.6](https://arxiv.org/html/2607.17746v1#S3.SS2)

## The upper bound for the layer size

Take $q=(m/N)/(1+D(j))^2$. Embed $[N]$ into the field of prime order $P$ with $2N<P<4N$. Choose $\ell=\lfloor Pq^{k-1}/4\rfloor$ and a uniform affine injection of $[\ell]$ into the field. Points occur with probability $\ell/P$, distinct pairs with probability $\ell(\ell-1)/(P(P-1))$. An arithmetic progression in the indices mapping into $[N]$ is an ordinary integer progression in its image, up to reversal. Every second difference of its representatives is divisible by $P$ and has absolute value below $2N$.

Restrict the grid to the inverse image of $C$ and delete one point from each cover member contained in the sampled grid. The surviving indices contain no progression, so
\[
 r_k(\ell)\ge |C|\frac{\ell}{P}
 \left(1-q^{1-k}\frac{\ell-1}{P-1}\right)
 \ge |C|\frac{\ell}{2P}.
\]
Consequently $|C|\le \beta N$ where $\beta=\min(1,8r_k(\ell)/\ell)$. Here $\ell\asymp T/(1+D(j))^{2(k-1)}\to\infty$. The dyadic index of $\ell$ is within $O_k(1+\log(2+D(j)))$ of $j$. Equation (2) gives
\[
 \log(1/\beta)\ge D(j)-O_k(1+(\log(2+D(j)))^{1/u}),
 \qquad \log(1/\beta)\le D(j)+O_k(1).
\]
The integer-length rounding in these inequalities costs a factor at most two in density.

Put $b=\lfloor8k^2qN\rfloor$. Counting the elements of each set outside its identifying subset gives
\[
 m!F_m(N)\le(\beta N)^m\sum_{t=0}^{\min(b,m)}\binom mt\beta^{-t}.
\]
Indeed there are at most $\binom Nt$ fingerprints of size $t$ and at most $(\beta N)^{m-t}/(m-t)!$ completions for each one. Now $b/m=O_k((1+D(j))^{-2})$. The sum of binomial coefficients up to $b$ is at most $\exp(m H(b/m))$ for $b/m\le1/2$, with $H$ the natural binary entropy. Including $\beta^{-b}$ makes the logarithm of the sum $o(m)$. Thus $(m!F_m)^{1/m}\le(1+o(1))\beta N$. The falling-product definition yields $s_m\le(m!F_m)^{1/m}+m$. Since $m/N=(T/N)^{1/(k-1)}\le N^{-\varepsilon/(k-1)}$, while $\beta\ge \exp[-O_k(1+(\log N)^{1/u})]$, the last $m$ costs $o(\beta N)$. This proves the left side of (1).

## The lower bound for the layer size

Let $h=\lceil2(k-1)D(j)/\log 2\rceil$, $Q=2^{j+h}$ and $q_0=3Q$. Then $Q=T^{1+o(1)}$ and $q_0=o(N)$. Choose a maximum free set in $[0,Q-1]$ and let $V\subseteq[N]$ consist of all of its lifts modulo $q_0$. Write $a=|V|/N$. Counting complete periods gives, for sufficiently large $N$,
\[
 a\ge\frac{1}{6}\frac{r_k(Q)}{Q}
 \ge \exp[-D(j)-O_k(1+D(j)^{1/u})].
\]
The second inequality is (2). A proper progression in $V$ must have step divisible by $q_0$. Indeed successive low digits have second difference divisible by $q_0$ and of magnitude at most $2(Q-1)$, and nonconstant digit progressions are forbidden. Consequently $V$ contains at most $|V|N/q_0$ progressions. Moreover
\[
 \frac{q_0 a^{k-1}}{T}\ge
 \exp[(k-1)D(j)-O_k(1+D(j)^{1/u})]\longrightarrow\infty.
\]

A uniform $2m$-subset of $V$ exists eventually, since $m=o(aN)$. Its expected number of progressions is at most
\[
 \frac{|V|N}{q_0}\left(\frac{2m}{|V|}\right)^k
 =\frac{2^k m T}{q_0a^{k-1}}=o(m).
\]
At least half of these sets contain at most $m$ progressions. Deleting a vertex from each leaves a free $m$-subset. Count its extensions to $2m$ elements to get
\[
 F_m(N)\ge\frac{\binom{|V|}{2m}}{2\binom{|V|-m}{m}}
 =\frac{\binom{|V|}{m}}{2\binom{2m}{m}}\ge 8^{-m}\binom{|V|}{m}.
\]
Since $\binom{|V|/8}{m}\le8^{-m}\binom{|V|}{m}$ when $m\le |V|/8$, this gives $s_m\ge aN/8$. This proves (1).

## The transition at bounded $T$

For $T$ bounded above, the same lower argument works with a sufficiently large **fixed** dyadic $Q$ depending only on the bound and $k$. The Behrend bound ensures $Q(r_k(Q)/Q)^{k-1}$ can be made arbitrarily large. Hence $s_m(N)/N$ stays bounded away from zero in this regime. For $T\to0$ it tends to one: when $m\to\infty$ take uniform $(m+d)$-sets in the whole interval with $d=o(m)$ and $d\gg mT$, for instance $d=\lceil m\sqrt T+\sqrt m\rceil$. Their expected edge count is $O_k(mT)$, so at least half extend a free $m$-set. The preceding double count loses only $2\binom{m+d}{m}=\exp(o(m))$. For bounded positive $m$ the conclusion follows by the union bound on forbidden progressions. Above the threshold, $T\to\infty$ implies $s_m/N\to0$ for nonempty layers by the classical sparse counting theorem of Balogh, Morris and Samotij. The extra estimate (1) identifies the actual logarithmic density at the effective smaller scale. [Balogh, Morris and Samotij, Independent sets in hypergraphs](https://doi.org/10.1090/S0894-0347-2014-00816-X)

## A common ambient experiment for the official comparison

For a target $T=2^j$ take one interval of length $N=2^{7j}$. For three-term progressions sample $m_3=2^{4j}$ points uniformly without replacement. For four-term progressions sample $m_4=2^{5j}$ points in the same way. In both cases the effective scale is exactly $2^j$. Define
\[
 I_k(j)=-\frac1{m_k}\log\Pr(\text{the sample contains no } k\text{-term progression}).
\]
These are finite expressions with no extremal-number input. By (1), $I_k(j)/D_k(j)\to1$ for both $k=3,4$. Indeed the probability is $\binom{s_{m_k}(N)}{m_k}/\binom N{m_k}$, and taking logarithms of the falling products changes $\log(N/s_{m_k})$ by at most $O(m_k/s_{m_k})=o(1)$ per sampled site. It follows that
\[
 \liminf_{j\to\infty}\frac{I_4(j)}{I_3(j)}
 =\liminf_{j\to\infty}\frac{\log(2^j/r_4(2^j))}{\log(2^j/r_3(2^j))},
\]
and likewise for limsup and all subsequential limits. In particular the unresolved strict first-crossing comparison is equivalent to the existence of $\eta>0$ with $I_4(j)\ge(1/2+\eta)I_3(j)$ for all sufficiently large $j$. This identifies an exact target for counting, and does not yet give the strict inequality. Direct sampling of such rare events can be expensive. [Crossing equivalence and its endpoint](H2CriticalExponent.md)

## All nonempty layers and tests of smooth proposed profiles

Inequality (1) also holds for **every nonempty layer** with $T\to\infty$, including those near the maximum possible size, without the upper restriction $T\le N^{1-\varepsilon}$. For the upper bound on $s_m$, nonemptiness gives $m\le r_k(N)\le\lceil N/\ell\rceil r_k(\ell)$ by interval partition. Hence $m\le \beta N$ (also immediate when $\beta=1$), so the additive $m$ costs at most an absolute factor in the preceding proof. For the other inequality consider first $\log(N/T)\le4kD(j)$. The dyadic indices of $N$ and $T$ differ by $O_k(1+D(j))$. Use $s_m\ge r_k(N)$ and (2) directly. Otherwise $Q=o(N)$ and
\[
 \frac{m}{aN}\le\exp[-4kD(j)/(k-1)+D(j)+O_k(1+D(j)^{1/u})]=o(1).
\]
The period construction applies verbatim. It also proves nonemptiness in that case.

For the exact dyadic diagonal $N=2^{kj}$, $m=2^{(k-1)j}$, let $v_j=s_m(N)/N$. The proofs give constants $A,B,K>0$ depending only on $k$ with
\[
 A\rho_{j+\lceil K j^{1/u}\rceil}\le v_j
 \le B\rho_{j-\lceil K\log(2+j)\rceil}
\]
for all large $j$. Use the period construction for the first inequality and the affine-grid construction for the second; $D(j)=O_k(j^{1/u})$ and $\rho_i$ is nonincreasing. Consequently for any proposed positive $f_j$ whose values at shifts $|h|=O(j^{1/u})$ stay within fixed factors of $f_j$, one has
\[
 \rho_j=\Theta(f_j)\quad\Longleftrightarrow\quad v_j=\Theta(f_j).
\]
For the reverse direction use the bounds on $v$ at $j-\lceil 2Kj^{1/u}\rceil$ and $j+\lceil 2K\log(2+j)\rceil$, whose shifted endpoints lie on opposite sides of $j$. This tests, for example, every profile $j^b\exp(-c j^{1/u})$ including its polynomial correction, in a single deterministic sparse counting problem per exponent.

## The opposite end of the scale

If $k\ge3$ is fixed, $m\to\infty$ and $T=m^{k-1}/N^{k-2}\to0$, the same layer has the explicit asymptotic
\[
 \log(N/s_m(N))\sim -m^{-1}\log\Pr([N]_m\text{ is }k\text{-free})
 \sim \frac{T}{2(k-1)}.
\]
Here $[N]_m$ denotes a uniform $m$-subset. To check the constant, the number of positive-difference progressions is $N^2/(2(k-1))+O_k(N)$. Their expected number $\mu$ in the uniform layer is asymptotic to $mT/(2(k-1))$.

First take the independent model with point probability $q\sim m/N$. Pairs of distinct progressions sharing exactly one point number $O_k(N^3)$. Pairs sharing two or more points number $O_k(N^2)$ since the positions of two shared points determine the second progression, and their union contains at least $k+1$ sites. Their joint-probability sum divided by the mean is $O_k(Nq^{k-1}+q)=o(1)$. Janson's inequality bounds the probability of no progression above by $\exp[-(1-o(1))\mathbb E X]$. Positive association of the decreasing avoidance events bounds it below by $(1-q^k)^{\#\mathrm{AP}}=\exp[-(1+o(1))\mathbb E X]$. [Janson, Poisson approximation for large deviations](https://doi.org/10.1002/rsa.3240010209)

For $\mu$ bounded away from zero, take point probabilities $(m\pm h)/N$ with $\sqrt{m\max(1,\mu)}\ll h\ll m$, possible because $\mu=o(m)$. The two binomial sample sizes miss the required side of $m$ with probability $\exp[-\omega(\max(1,\mu))]$ by a Chernoff bound. Since the conditional avoidance probability decreases with sample size, these two independent-model estimates squeeze the logarithm for the uniform layer to $-(1+o(1))\mu$. When $\mu\to0$, the first two Bonferroni bounds in the uniform model suffice. Disjoint pairs contribute $O(\mu^2)$, and overlapping pairs contribute $o(\mu)$ by the same counts. Passing to subsequences covers arbitrary oscillation of $\mu$.

Finally set $L=\log(N/s_m)$ and $I=-m^{-1}\log\Pr([N]_m\text{ is free})$. In the falling products defining $I$, each term is $\int_{s_m}^N (t-i)^{-1}\,dt$, with $0\le i<m$. Thus $L\le I=o(1)$, whence $s_m/N\to1$. Bounding those same integrals by $L/(1-(m-1)/s_m)$ gives $I\sim L$ even when the deficit is smaller than $m/N$.
