# Additive energy and local pattern planting in progression-free maximizers

Fix an integer $k\ge3$. Let $r_k(N)$ denote the largest size of a subset of $[1,N]$ avoiding proper $k$-term arithmetic progressions. Take any maximizer $E$, and set $e=|E|=r_k(N)$, $\delta=e/N$ and $D=\log(1/\delta)$, using natural logarithms. The following bounds hold for arbitrary integer $N\ge1$, with constants independent of the maximizer and of the coefficients of the linear equation.

* The additive energy satisfies $\mathcal E(E)\le e^3\delta^{1/16}\exp(O_k(\sqrt{1+D}))$.
* For any nonzero integers $u,v,w$ and any integer $h$, the number of ordered triples $ux+vy+wz=h$ in $E^3$ is at most $e^2\delta^{1/24}\exp(O_k(\sqrt{1+D}))$.

For $k\ge4$, the second estimate increases the number of sites that can be prescribed in translated patterns while changing $o(e)$ sites of any maximizer. Every fixed exponent $a<25/24$ is admissible for a planting budget of $\delta^{-a}$ sites. These are paper proofs.

## Comparing densities at integer scales

Write $\rho(n)=r_k(n)/n$. For nonnegative integers $i,l$,
$$
\rho(2^{i+l})\ \ge\ \tfrac12\rho(2^i)\rho(2^l).
$$
For $l\ge1$, take maximizing digit sets $A\subset\{0,\ldots,2^i-1\}$, $B\subset\{0,\ldots,2^{l-1}-1\}$. The set $A+2^{i+1}B$ lies in $\{0,\ldots,2^{i+l}-1\}$ and has size $|A||B|$. Along an ordinary progression in this set all second differences of the low digits are multiples of $2^{i+1}$ of absolute value at most $2(2^i-1)$. Thus the low digits form an ordinary progression. A nonconstant one contradicts the choice of $A$. If the low digits are constant, a proper progression gives a nonconstant progression in $B$. Partitioning $\{0,\ldots,2^l-1\}$ into halves gives $r_k(2^{l-1})\ge r_k(2^l)/2$. The case $l=0$ follows from $\rho(1)=1$.

Given $1\le n\le N$, put $i=\lceil\log_2 n\rceil$, $J=\lceil\log_2 N\rceil$. Monotonicity of $r_k$ gives $\rho(n)\le2\rho(2^i)$. Since $N\le2^J<2N$, two intervals of length at most $N$ give $\rho(2^J)\le2\rho(N)$. Also $J-i\le1+\log_2(N/n)$. The product inequality and Behrend's bound $\rho(2^l)\ge\exp(-O_k(\sqrt{1+l}))$ now give
$$
\rho(n)\le8\,\delta/\rho(2^{J-i})
\le 8\,\delta\exp\!\left(O_k(\sqrt{1+\log(N/n)})\right). \tag{1}
$$
In particular, for $n\ge cN\delta^s$ with fixed $c,s>0$, the exponential error in (1) is $\exp(O_{k,c,s}(\sqrt{1+D}))$. Szemerédi's theorem gives $D\to\infty$. Behrend also gives $D=O(\sqrt{\log(2N)})$. [Behrend's bound and its generalization](https://arxiv.org/abs/0811.3057)

## Energy and three-variable equations

Define $\mathcal E(E)=\#\{(x_1,x_2,x_3,x_4)\in E^4:x_1+x_2=x_3+x_4\}$ and $\eta=\mathcal E(E)/e^3\le1$. The Reiher–Schoen form of the Balog–Szemerédi–Gowers theorem gives a nonempty $B\subset E$ of size $b\ge c\sqrt\eta\,e$ satisfying $|B-B|/b\ll\eta^{-4}$. Ruzsa's progression-free difference-set bound gives $|B-B|/b\gg \rho(b)^{-1/4}$. Therefore $\eta\ll\rho(b)^{1/16}$. If $\eta\le\delta$, the claimed bound holds immediately. Otherwise $b\ge cN\delta^{3/2}$, and (1) proves the energy estimate. [Reiher and Schoen, Theorem 1.2](https://arxiv.org/pdf/2308.10245) [Ruzsa, Arithmetical progressions and the number of sums](https://doi.org/10.1007/BF02454387) [The difference-set formulation, Theorem 1 in Schoen](https://doi.org/10.1007/s11139-025-01157-9)

Let $q e^2$ count the solutions of $ux+vy+wz=h$, where $q\le1$. As a first consequence,
$$
q e^2 \le \sqrt{e}\,\|1_{uE}*1_{vE}\|_2
\le \sqrt{e\,\mathcal E(E)}.
$$
Indeed $h-wE$ has $e$ elements, and the squared convolution norm is the scalar product of the two difference-representation functions of $uE,vE$. Both have squared norm $\mathcal E(E)$, since dilation by a nonzero integer is injective. This already bounds $q$ by $\delta^{1/32}\exp(O_k(\sqrt{1+D}))$.

For the stronger power, assume $q>0$. On two copies of $E$ join $x,y$ when $ux+vy\in h-wE$. The edge density is exactly $q$. The four-edge walk lemma of Reiher and Schoen, used with its auxiliary parameter $1/2$, gives $B\subset E$, $b=|B|\ge qe/2$, such that every ordered pair $a,a'\in B$ is joined by at least $c q^4 e^2 b$ walks
$$
a,\ y_1,\ z,\ y_2,\ a'.
$$
The four edge labels $s_1=ua+vy_1$, $s_2=uz+vy_1$, $s_3=uz+vy_2$, $s_4=ua'+vy_2$ lie in $h-wE$. Their alternating sum is $u(a-a')$. For fixed $a$, the labels determine the walk successively because $u,v\ne0$. Fix one ordered pair for each difference in $B-B$. The resulting label quadruples for different differences are disjoint, so
$$
|B-B|\,c q^4e^2 b\le e^4,\qquad |B-B|/b\ll q^{-6}.
$$
Ruzsa's bound gives $q\ll\rho(b)^{1/24}$. If $q\le\delta$ the desired estimate holds directly. Otherwise $b\ge N\delta^2/2$, so (1) supplies the stated uniform bound. This applies equally to inhomogeneous equations and to triples with repeated coordinates. [Reiher and Schoen, Lemma 2.1](https://arxiv.org/pdf/2308.10245) [Progression-free difference-set inequality](https://doi.org/10.1007/s11139-025-01157-9)

## Consequence for planting finite patterns

Suppose $k\ge4$. Divide $[1,N]$ into $b_0$ contiguous blocks of lengths differing by at most one. In each block prescribe a $k$-free pattern of at most $h_0$ sites and diameter at most half the shortest block length. Write $T=b_0h_0$. If $T^3/N$ is sufficiently small and the block lengths are at least two, there are translations of the patterns and a $k$-free set $A$ containing them for which
$$
|E\triangle A|\ll_k T+T^2+(T e^2/N)\,\delta^{1/24}\exp(O_k(\sqrt{1+D})). \tag{2}
$$

Choose the translations independently and uniformly among the legal shifts. A fixed site of a block of length $l$ is planted with probability at most $2h_0/l\ll T/N$. This also holds after revealing the other blocks. To count three-term progressions meeting two planted patterns, reveal a pair of labels from the same block. For a progression meeting three patterns, reveal a pair from different blocks. In either case each of at most three possible remaining sites in an unrevealed block has the same conditional hit bound. There are at most $T^2$ ordered pairs of labels. With probability at least $3/4$ there is no such progression. A $k$-term progression spanning multiple blocks has a consecutive triple spanning multiple blocks, so the planted union is then $k$-free.

A progression using exactly one planted site has at least three different indices occupied by old sites of $E$. Fix the planted index and three of the remaining indices $i<j<l$. The three old coordinates satisfy
$$
(l-j)x_i-(l-i)x_j+(j-i)x_l=0 .
$$
All coefficients are nonzero, and the three values determine at most one entire progression. The probability that its required new site is planted is $O(T/N)$. The uniform triple bound therefore gives the last term of (2) as an upper bound for the expected number of these progressions. For two or more planted sites, assigning two such sites to two positions bounds the number deterministically by $O_k(T^2)$. Markov's inequality allows the expected contribution times four together with a $k$-free planted union. If the expectation vanishes the count vanishes almost surely. Every progression in the enlarged set has some old site outside the planted union. Deleting one such point per progression proves (2).

For fixed $a<25/24$ and $T\le\delta^{-a}$, the final term of (2), divided by $e$, is $\ll\delta^{25/24-a}\exp(O_k(\sqrt{1+D}))=o(1)$. The terms $T,T^2$ are $N^{o(1)}$ by Behrend and $e=N^{1-o(1)}$, so $T^3/N\to0$ as well. Using only the energy estimate gives the corresponding range $a<33/32$.

For $k=4$ and fixed $0<a<25/24$, take $b_0=\lfloor\delta^{-a}\rfloor$. For each integer $q_0\ge2$, fix a finite four-free pattern $F_{q_0}$ that needs more than $q_0$ three-free colors. Choose $q_0(N)\to\infty$ slowly so its pattern fits and $b_0|F_{q_0}|\le\delta^{-a'}$ with $a<a'<25/24$. Every interval of length at least $2\lceil N/b_0\rceil$ contains a complete block and hence one such copy in $A$. This holds after changing $o(r_4(N))$ sites of each prescribed maximizer. [Balogh, Liu and Sharifzadeh, Corollary 4.1](https://arxiv.org/pdf/1605.03172)
