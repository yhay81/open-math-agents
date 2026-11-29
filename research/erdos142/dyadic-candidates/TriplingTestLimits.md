# Two limitations of the tripling-orbit obstruction

The four-term curvature inequality forces a cost along $d,3d,9d,\ldots$ whenever all symmetric pairs $a\pm3^jd$ remain available. We describe two different tests which large examples pass.

## Finitely many fixed centres on the real circle

Given finitely many prescribed centres $a_1,\ldots,a_L\in\mathbb T$ and $\eta>0$, there is a finite union of open arcs $B$ with $|B|>1-\eta$ such that, for each tested centre, the set of $d$ with $a_i\pm3^jd\in B$ for $0\le j<t$ has measure $O_{L,\eta}(3^{-t})$. Every infinite survivor at a tested centre is a terminating ternary rational.

For a symmetric open set $D$ centred at zero, identify the map $d\mapsto3d$ with the ternary digit shift. Fix a large $r$, then a large $m$. A cylinder word is forbidden when its first block of $m$ digits is lexicographically less than or equal to each of its next $r$ nonoverlapping $m$-digit blocks. Under Haar measure the blocks are independent and uniform among $3^m$ possibilities. If they are distinct, by symmetry the probability that the first block is smallest is at most $1/(r+1)$. The probability of any tie is at most $\binom{r+1}{2}3^{-m}$.

Exempt words starting with $0^m$ or $2^m$ from this prohibition. Additionally forbid $0^m$ followed by a nonzero digit and $2^m$ followed by a digit different from two. The additional measure is at most $4\cdot3^{-(m+1)}$. Remove the finitely many closed forbidden cylinders and their reflections. The remaining symmetric open set $D$ contains a neighbourhood of zero and has measure greater than $1-\eta/L$ for appropriate $r,m$.

A surviving block outside the two exempt blocks has a strictly smaller block beginning $m,2m,\ldots,rm$ digits later. After at most $3^m$ strict descents it reaches an exempt block, in at most $rm3^m$ digit shifts. From then the transition prohibition forces the same digit at every step until the test horizon. Thus the number of length-$t$ digit prefixes of survivors is bounded by a constant independent of $t$. Infinite survivors have eventually constant digits zero or two, both representing terminating ternary rationals. Closed forbidden cylinders handle the ambiguity at ternary endpoints.

Take $B=\bigcap_i (a_i+D)$. Its measure exceeds $1-\eta$, and $a_i+d\in B$ implies $d\in D$. This proves the simultaneous assertion. The centres need not all belong to $B$.

## All centres on a single finite prime grid

For every fixed $\beta<1/\sqrt3$ and every sufficiently large prime $q$, there exists $B_q\subset\mathbb F_q$ of density $\beta-o(1)$ such that for **every** $a\in\mathbb F_q$ and $d\ne0$, some point of the full symmetric orbit $a\pm3^jd$ is absent. Here $1/\sqrt3>5/9$.

For $q\ge5$ put $H_q=\langle3,-1\rangle\subset\mathbb F_q^\times$ and $h_q=|H_q|$. If $-1\in\langle3\rangle$, then $q\mid3^{h_q/2}+1$. Otherwise $q\mid3^{h_q/2}-1$. Hence $h_q\ge2\log_3(q-1)$. The orbit point set is $a+dH_q$. Starting from independent inclusion probability $\beta$, the expected number of such fully present orbits is at most $q(q-1)\beta^{h_q}=o(q)$. Delete one site from every fully present orbit. The expectation of the original size minus the number of deletions is at least $\beta q-o(q)$, giving the claimed example (and further trimming is possible).

The same reasoning covers any fixed set $S$ of prime factors of the grid denominator, with the curvature multiplier chosen suitably. For additive order $l\ge3$ coprime to 3, the group $H_l=\langle3,-1\rangle\subset(\mathbb Z/l)^\times$ has $|H_l|\ge2\log_3(l-1)$ by the same argument, since $-1$ has order two when $l>2$. In $\mathbb Z/q$, a step of order $l$ has $|H_l|$ distinct symmetric orbit points and there are $\varphi(l)$ such steps. For any $\beta<1/\sqrt3$ there is $\Delta>0$ with $l\beta^{|H_l|}\ll_\beta l^{-\Delta}$. The series of $l^{-\Delta}$ over positive integers with prime factors in $S$ converges by the finite Euler product. Choose $M$ divisible by every $l$ up to a fixed large cutoff. The expected number of surviving orbits of orders $l\nmid 2M$ divided by $q$ is at most
$$
 \sum_{l\mid q,\ (l,3)=1,\ l\nmid2M}\varphi(l)\beta^{|H_l|},
$$
which is uniformly as small as desired for $S$-smooth $q$. Steps of noncoprime order enter a periodic cycle after their 3-primary part vanishes. Choosing $5/9<\beta<1/\sqrt3$ leaves room to delete all offending periodic orbits while retaining density strictly greater than $5/9$ on each such grid, including grids $18\cdot2^j$.

The continuous construction tests finitely many fixed centres. The finite construction tests every centre on each chosen grid; its boards may vary with the denominator. Neither construction asserts existence of a single continuous curvature energy or of an open circle board of that density satisfying the escape test at all continuous centres. They explain why an upper bound for arbitrarily many arcs needs additional information beyond either of these separate tests.
