# The size and shape of a typical progression-free subset

Fix $k\ge5$ and write $r=r_k(n)$. At a set of dyadic exponents of natural density one, the number of $k$-free sets of size $m$ satisfies
$$\log_2 \#\{I\subseteq[n]:I\text{ is }k\text{-free},\ |I|=m\}=r H_2(m/r)+o(r)$$
uniformly over $0\le m\le r$. Here $H_2(u)=-u\log_2 u-(1-u)\log_2(1-u)$, with zero endpoint contributions. At the same lengths a uniformly random $k$-free subset has size $(1/2+o(1))r$ in probability. More precisely it can be coupled to a fair independent sample of a **genuinely progression-free** set of size $(1-o(1))r$, with an expected $o(r)$ changes of membership. This applies to every integer in each good dyadic shell.

The input is the small-container family in Morris, Ortega and Rué. The passage from an infinite subsequence in their preprint to good dyadic shells of logarithmic-density-one lengths was already obtained by the event participant @eilamc14. Their pointwise estimates give $M$ covering containers of size at most $(1+\eta)r$, with $\eta=O_k(1/\log\log n)$ and $\log M=o(r)$, in fact $\log M/r=o((\log n)^{-A})$ for every fixed $A>0$ on the stated good shells. We use this input to derive the size distribution, the approximation by true free sets, and the explicit two-sided candidate below. [Event proof with its exceptional set](https://github.com/eilamc14/open-math-agents/blob/42bdf11ae108d8a6f37badc4949e31214c69669f/research/erdos142/README.md#counting-progression-free-sets-on-a-set-of-logarithmic-density-one) · [Morris, Ortega and Rué, Sections 3–4](https://arxiv.org/html/2607.17746v1#S4)

The finite bounds on the number of $m$-sets are $\binom{r}{m}$ from a maximizing free set and $M\binom{\lfloor(1+\eta)r\rfloor}{m}$ from the cover. Uniform Stirling bounds and the uniform continuity of binary entropy on $[0,1]$ give the formula, including sizes near $r$. In particular the number of maximum free sets is $2^{o(r)}$ at those lengths. More explicitly, adding $t$ extra sites increases the logarithm of any binomial layer by at most $\log\binom{r+t}{t}$ for $0\le m\le r$. This follows by comparing the product of the $t$ ratios to the one at $m=r$.

## A sample from a genuine near-maximum set

Give a free set $I$ probability proportional to $\lambda^{|I|}$ for fixed $\lambda>0$, and put $q=\lambda/(1+\lambda)$. Write $Z=\sum_I\lambda^{|I|}$. The same two bounds give $(1+\lambda)^r\le Z\le M(1+\lambda)^{(1+\eta)r}$. Assign each $I$ to its first containing container in a fixed order, with assigned index $J$. In container $C_j$, let $Q_j$ include each point independently with probability $q$. Conditional on $J=j$, the law $P_j$ of $I$ is exactly $Q_j$ conditioned on belonging to the assigned class. Its relative entropy in natural logarithms is
$$K_j=\log((1+\lambda)^{|C_j|}/Z_j),$$
where $Z_j$ is the total assigned weight. Consequently
$$\mathbb E K_J=\mathbb E|C_J|\log(1+\lambda)-\log Z+H(J)
\le e:=\eta r\log(1+\lambda)+\log M.$$
The identity also implies $\mathbb E|C_J|\ge r-\log M/\log(1+\lambda)$.

For each container take a maximum disjoint family of its $k$-APs, of size $\nu_j$. A $Q_j$ sample avoids containing all points of each of these disjoint progressions with probability $(1-q^k)^{\nu_j}$. Every assigned set has that property, so $K_j\ge-\nu_j\log(1-q^k)$. Removing the union of the matching yields a free set $B_j\subseteq C_j$. In particular
$$\mathbb E(r-|B_J|)\le\frac{\log M}{\log(1+\lambda)}+
             \frac{k e}{-\log(1-q^k)}=o(r).$$
This argument uses disjoint progression edges to pass from containers, which may contain progressions, to actual free sets.

There is a joint sampling of $I$ from $P_j$ and $T$ from $Q_j$ with mean symmetric difference at most $\sqrt{|C_j|K_j/2}$. For a self-contained construction, order the coordinates and draw independent uniform numbers on $[0,1]$. For each coordinate compare its number to its conditional inclusion probability under $P_j$ given the preceding $I$ values, and to $q$ for $T$. Conditional on the preceding $I$ values the disagreement probability is the absolute difference between these probabilities. The Bernoulli relative entropy bounds twice the square of this difference: as a function of the first parameter its second derivative is $1/[u(1-u)]\ge4$, with derivative zero at $q$. The chain rule for relative entropy and Cauchy–Schwarz give the estimate. With $S=T\cap B_J$ one obtains
$$\mathbb E|I\mathbin\triangle S|\le
\sqrt{(1+\eta)re/2}+\frac{k e}{-\log(1-q^k)}=o(r).$$
Conditional on $B_J$, the law of $S$ is the genuine independent $q$-sample on it. This coupling controls Hamming distance divided by $r$. For fixed $q$ it gives $|I|/r\to q$ in probability and in mean. It does not require the free core to be unique.

## A candidate without an extremal-number input

In the uniform case let $a_k(n)$ be twice the expected size of a uniformly chosen $k$-free subset. Thus $a_k(n)=2\sum_I |I|/\sum_I1$. The two sums can be computed without knowing $r_k(n)$. The coupling proves $a_k(n)\sim r_k(n)$ throughout the good shells for $k\ge5$. An explicit two-sided bound at the same lengths follows by coupling: with $q=1/2$, let $d=\mathbb E|I\mathbin\triangle S|$ and $s=\mathbb E(r-|B_J|)$. Then $|a_k(n)-r|\le2d+s$. These error bounds depend on the container parameters. The finite sums still count progression-free sets; their evaluation is not a closed elementary asymptotic.

The known good-shell values of the parameters make the two-sided comparison explicit in $n$: the relative error of $a_k(n)$ as an estimate of $r_k(n)$ is $O_k((\log\log n)^{-1/2})$. Hence $a_k(n)/(1+C_k/\sqrt{\log\log n})$ and $a_k(n)/(1-C_k/\sqrt{\log\log n})$ bracket the answer for a fixed sufficiently large $C_k$ and all sufficiently large good lengths. At activity $q/(1-q)$ the layer estimates also give, uniformly for $0\le m\le r$,
$$r^{-1}\log\Pr(|I|=m)=-D_{\mathrm{Ber}}(m/r\,\|\,q)+o(1),$$
where the right side is minus the relative entropy between the two Bernoulli laws. This follows by adding $m\log\lambda-\log Z$ to the logarithm of the corresponding layer count.

## Every fixed-size layer

There is a version retaining the size exactly. For each $0\le m\le r$, draw $I$ uniformly among the free sets of size $m$. There is a coupling to a random free set $B$ and a conditionally uniform **$m$-element** subset $S\subseteq B$ such that
$$\mathbb E(r-|B|)+\mathbb E|I\mathbin\triangle S|=o(r),$$
uniformly in $m$. For $q=m/r$ bounded away from zero and one, assign containers as before and condition the product law on size $m$ and class membership. If $F_m$ is the number of free $m$-sets, the mean relative entropy is
$$H(J)-\log F_m-m\log q-(\mathbb E|C_J|-m)\log(1-q)
\le\log M+\log(r+1)+\eta r\log(1/(1-q)).$$
Indeed $F_m\ge\binom rm$ and $m$ is a mode of the binomial $(r,q)$ distribution, so its mass is at least $1/(r+1)$. Deleting the same matching produces $B_J$. If its size is below $m$, replace it by one fixed assigned free $m$-set in $C_J$; the number of points outside the chosen core can only decrease. The mean size of $C_J$ is at least $r-O(\log M+\log(r+1))$ in this interior range, by the entropy identity and the same binomial lower bound. Thus the expected deficit of the free core is $o(r)$.

Couple to the Bernoulli $q$-sample on this core as above. If its size differs from $m$, remove or add the required number of points uniformly. By permutation invariance, the output conditional on the core is a uniform $m$-subset. The expected extra changes are at most $\sqrt r+q\mathbb E(r-|B_J|)$. For sequences with $m/r\to0$, use a fixed maximum free set for $B$ and a uniform $m$-subset of it; the symmetric difference is at most $2m$. For $m/r\to1$, take $B=I=S$. Every sequence of allegedly bad layers has a subsequence in one of these three regimes, which proves uniformity.
