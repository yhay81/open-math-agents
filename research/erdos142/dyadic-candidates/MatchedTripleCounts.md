# Near-extremal sets with the uniform random triple count

Fix k≥4. Let $N=2^j$, $r=r_k(N)$ and $D=\log(N/r)$. For every sufficiently large j there is an integer
$$
a_0\ge r\exp[-C\sqrt{1+D}]
$$
such that **for every prescribed size** $3\le a\le a_0$ there is a k-term-progression-free $A\subset[1,N]$ of exactly a sites with
$$
\left|T_3(A)-T_3([1,N])\frac{a(a-1)(a-2)}{N(N-1)(N-2)}\right|\le 3(a-1)/4 .
$$
All these sets are subsets of a single k-free set X with $|X|\ge3r/32$ and every one extends by at least one further site within X. The centre of the estimate is the **exact mean** for a uniformly chosen a-element subset of the same interval. At $a=a_0$ the relative error is $O(N/a_0^2)=N^{-1+o(1)}$. Thus the largest k-free size subject to this triple-count constraint has logarithmic density deficit between D and $D+O(\sqrt{1+D})$ at every dyadic length. Allowing auxiliary cells gives both integers immediately bracketing the mean, as well as a whole interval of attainable counts. [Exact integer counts and finite verification](triple-balance/ExactTripleCounts.md)

The explicit growth of D is still open. The size is near-extremal on the logarithmic density scale.

## Three separated copies produce more triples than the random benchmark

Let $L=N/32$, choose a largest k-free $B\subset[1,L]$ and write $b=|B|$. Partition into 32 intervals to obtain $b\ge r/32$. Form
$$
X=B\cup(6L+B)\cup(12L+s+B)
$$
with $-2(L-1)\le s\le2(L-1)$. The largest site is at most 15L, the widths of the three occupied intervals are at most L−1, and any gap between them exceeds L. A progression meeting more than one interval has step greater than L and hence at most three terms. Thus X is k-free and $m=|X|=3b$.

The integers $b_1+b_3-2b_2$, where the three coordinates vary over B, take at most $4L-3$ values. Choose −s to be the most popular. Every such representation gives a different positive-step progression across the three intervals. Therefore $T_3(X)\ge b^3/(4L-3)$. Put $H(a)=T_3([1,N])(a)_3/(N)_3$, where $(z)_3=z(z-1)(z-2)$. Since $T_3([1,N])\le N^2/4$ and $(m)_3/(N)_3\le(m/N)^3$, we get $H(m)\le 27 b^3/(4N)<T_3(X)$. Three separated translates of an extremizer are the construction used by Fox and Pohoata. The choice of a single popular shift here ensures the required sign in a dyadic ambient interval. [Fox–Pohoata, Section 2](https://arxiv.org/pdf/1908.09905#page=6)

## A three-free circle filter gives fewer triples

Let $\alpha=m/N$ and $R=\lceil\alpha^{-2}\rceil$. Take an ordinary three-free set of size $r_3(R)$ in $[0,R)$ and form a union of arcs of width $w=1/(2(2R+1))$ around its labels divided by $2R+1$. The measure of this union is $\mu=wr_3(R)$. Choose an independent uniform circle translation u and slope $\theta$ and put $x\in Y$ precisely when $x\in X$ and $u+x\theta$ falls in the union. The indicators of distinct points are pairwise independent, and a fixed three-term progression survives with probability $\mu w/2$. Indeed the three labels of a surviving progression must be equal by the midpoint equation and the spacing of the arcs. Within one arc the measure of possible starts for a given small real step h is $(w-2|h|)_+$, with integral $w^2/2$. [Circle filter and proof](RelativeProgressionDegree.md)

Consequently $\mathbb E|Y|=\mu m$, $\operatorname{Var}|Y|\le\mu m$, and $\mathbb E T_3(Y)\le\mu w m^2$. By the Behrend bound, $\mu\ge\exp[-C\sqrt{1+\log R}]$. We have $\alpha\to0$ by Szemerédi and $m=N^{1-o(1)}$ by Behrend, so $\mu m\to\infty$ and $\mu^2R\alpha\to\infty$. The probability of $|Y|<\mu m/2$ is at most $4/(\mu m)$. For every $a\ge\mu m/2$, eventually $H(a)\ge c\mu^3m^3/N$ with an absolute c>0, from its displayed formula and $T_3([1,N])\asymp N^2$. Markov's inequality bounds the probability that $T_3(Y)$ reaches this last threshold by $O(w/(\mu^2\alpha))=o(1)$. Select Y with $|Y|\ge\mu m/2$ and $T_3(Y)<H(|Y|)$. The strict inequalities for Y and X guarantee $Y\subsetneq X$. Also $\alpha\ge 3r/(32N)$, so $a_0=|Y|\ge r\exp[-C\sqrt{1+D}]$. [Behrend bound and its refinements](https://arxiv.org/abs/2406.12290)

## Every size up to the threshold

For each $3\le a\le a_0$, choose a uniform a-element subset separately in Y and in X. The expected triple count in each sample equals the original count times $(a)_3/(|S|)_3$, for $S=Y,X$. The means lie on opposite sides of $H(a)$. There are therefore two actual a-subsets of X on opposite sides. Exchange one point at a time to connect them through a-subsets of X. A given point in an a-element set belongs to at most $3(a-1)/2$ proper ordinary triples: fix each other point and its two positions in the ordered triple, or count at most a−1 endpoint appearances and at most $(a-1)/2$ middle appearances. For the endpoint bound, each other point of the set can serve as middle term in at most one triple having the given endpoint. The absolute change under a swap is at most the larger of the two incident counts, hence at most $3(a-1)/2$. At the crossing, the nearer endpoint is within $3(a-1)/4$ of the target. Since $a\le|Y|<|X|$, it can be enlarged inside X.

Writing $U(A)=a+2T_3(A)$ for the directed count including the constant triples, the same sets satisfy $U(A)=(a/N)^3U([1,N])+O(a)$. The fixed-size and independent-density benchmarks differ by $O(a)$ uniformly in $1\le a\le N$, by expanding the falling factorials. At $a=a_0$, the normalization by the random benchmark has relative error $O(N/a_0^2)$. These sets realize the remaining branch with $T_3(A)=N^{2-o(1)}$; the normalized count is as small as its random-density benchmark. [Upper estimates using the measured triple count](TripleCountDiscount.md)
