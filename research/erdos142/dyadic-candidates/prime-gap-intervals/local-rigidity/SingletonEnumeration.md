# A quasi-polynomial counting optimal progression transversals

For integers $n>M\ge1$, let $H(n,M)$ count the subsets of $[0,nM)$ with exactly $M$ points meeting all ordinary $n$-term arithmetic progressions of positive difference. The $M$ disjoint consecutive blocks of $n$ sites require at least $M$ points, so a positive count describes all minimizers. In particular $H(n,M)>0$ exactly when $r_n(nM)=nM-M$.

For fixed $M$, $H(n,M)$ is a quasi-polynomial in $n$, of degree $M$ and period dividing $L=\operatorname{lcm}(1,\ldots,M)$. Its leading term is

$$\frac{G_M}{M!L^M} n^M,\qquad G_M=\prod_{p^a\,\Vert\,L} (p!)^{(p^a-1)/(p-1)}.$$

The product runs over the maximal prime powers of $L$. A uniform relative estimate holds whenever $n\ge4ML$:

$$ H(n,M)=\frac{G_M}{M!}\left(\frac nL\right)^M\exp\!\big(O(M^2L/n)\big). $$

Consequently whenever $M\to\infty$ and $n\ge4ML$, one has $\log H=M\log n-(1/2+o(1))M^2$. In particular, if $M\sim c\log n$ for fixed $0<c<1$, then $\log H=(c-c^2/2+o(1))(\log n)^2$.

## Characterizing the singleton transversals

A candidate selects one site $x_i=in+a_i$, $0\le a_i<n$, in every block $i=0,\ldots,M-1$. It is a hitting set if and only if both conditions hold:

1. $a_0\ge a_1\ge\cdots\ge a_{M-1}$.
2. For each $1\le d\le M$ every $d$ consecutive sites $x_i$ represent all residues modulo $d$.

The first condition is necessary because a gap greater than $n$ leaves a progression of step one. For the second condition, the corresponding $d$ blocks contain $d$ disjoint $n$-term progressions of step $d$. These are the local observations also used by [Korsky, Section 2](https://arxiv.org/html/2606.01780v2#S2).

Conversely every possible progression has difference $d\le M$ because $M<n$. Condition 2 implies that each residue is hit once in the first and last $d$ blocks, and that consecutive hits of that residue occur $d$ block indices apart. Condition 1 makes their gap at most $dn$. Thus the initial, terminal and intervening unhit strings in each residue all have fewer than $n$ sites.

## Classifying the congruence patterns

For each $p^a\Vert L$, choose a permutation $F_p$ of $\mathbb Z/p^a\mathbb Z$ preserving congruence modulo every power $p^j$, $j\le a$, in both directions. Such permutations correspond to automorphisms of the finite rooted $p$-ary tree whose level $j$ consists of residue classes modulo $p^j$. At each of its $(p^a-1)/(p-1)$ internal nodes one can permute the $p$ children freely. Let $\mathcal G_M$ be the product of these choices; its order is $G_M$. Each tuple determines a permutation $\Phi$ modulo $L$ by the Chinese remainder theorem.

Condition 2 holds precisely when $x_i\equiv\Phi(i)\pmod L$ for some $\Phi\in\mathcal G_M$. In fact, when $m=p^j\le M$, subtracting one complete window of length $m$ from the next yields $x_{i+m}\equiv x_i\pmod m$. The first $m$ sites give a permutation of the classes. The permutations for different powers of a prime are compatible since they are reductions of the same $x_i$, giving the claimed tree map. Every maximal prime power is at most $M$, so all its classes occur and the tuple is unique. Conversely any tuple induces a permutation modulo each $d\le M$, by taking the appropriate prime-power reductions. Any $d$ consecutive indices then have complete image modulo $d$.

## Counting the integer lifts

Given a tuple $\Phi$, set

$$ u_i=(\Phi(i)-in)\bmod L\quad(0\le u_i<L),\qquad b=\#\{i<M-1:u_i<u_{i+1}\},\qquad K=\left\lfloor\frac{n-1-u_0}{L}\right\rfloor. $$

The offsets are $a_i=u_i+Lz_i$. They are nonincreasing when the integers $z_i$ are nonincreasing and have a compulsory strict drop at each of the $b$ indicated positions. Once this holds the original bounds on all offsets reduce to $z_{M-1}\ge0$ and $z_0\le K$. Subtracting the appropriate remaining number of compulsory drops gives an ordinary weakly decreasing sequence of $M$ integers in $[0,K-b]$. Thus the exact formula is

$$ H(n,M)=\sum_{\Phi\in\mathcal G_M}\binom{K-b+M}{M}.$$

Here a binomial coefficient with upper argument below $M$ is zero. Its upper argument is always nonnegative, because $K\ge-1$ and $b\le M-1$. For each fixed residue of $n$ modulo $L$, the numbers $u_i$ and $b$ are fixed and $K$ is affine in $n$. The usual binomial polynomial automatically vanishes for the required initial values, proving the asserted quasi-polynomial throughout $n>M$.

For $n\ge4ML$, every factor in the numerator of the binomial is $n/L+O(M)$ with an absolute constant, uniformly for all tuples. Bounding the logarithmic error of the $M$ factors proves the relative estimate. Finally, the prime number theorem gives $\log L\sim M$ and

$$\log G_M=\sum_{\sqrt M<p\le M}\log(p!)+o(M^2)=(1/2+o(1))M^2.$$

For $p\le\sqrt M$, each contribution is at most $2M\log p$, totaling $O(M^{3/2}\log M)$. For larger primes use $\log(p!)=p\log p+O(p)$ and partial summation of $\sum_{p\le x}\log p\sim x$. Since $\log M!=o(M^2)$ and $M^2L/n=O(M)$ in this range, the logarithmic asymptotic follows.

The accompanying `count.py` compares the formula with direct tests of every progression on all small singleton candidates. For $M=1$, the empty product $\mathcal G_1$ has one member and the formula reads $H(n,1)=n$.
