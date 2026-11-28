# Pair-consistent local distributions for the 3AP extremal problem

Let $V$ be any finite set of $N$ distinct integers. Regard nonconstant three-term progressions as three-element hyperedges. Fix $2\le t\le N$. For each $S\subset V$ with $|S|\le t$, allow a probability distribution on the independent subsets of the entire induced hypergraph on $S$. Require that, for any two such local distributions, their restrictions to any one or two common vertices agree. Maximize the sum of the one-point inclusion probabilities.

There are absolute $c>0,C\ge1$ for which this relaxation has value at least
$$
 c N \,\frac{r_3(\lceil C t^3\rceil)}{\lceil C t^3\rceil}
 \ \ge\ N\exp(-O(\sqrt{\log(2t)})).
$$
In fact every one-point inclusion probability can be made equal to a common $s$ of the stated order, and every two distinct points can be made exactly independent. The lower bound applies to all degree-two inequalities valid on the independent sets in any one bag of at most $t$ vertices. The common matrix of moments indexed by the empty set and individual vertices is positive semidefinite as well: its covariance on the vertex coordinates is $s(1-s)$ times the identity.

## An injective finite-field model of a small set

For $S=\{x_1,\ldots,x_m\}$ with $2\le m\le t$, take one row $e_i+e_k-2e_j$ for each true relation $x_i+x_k=2x_j$ with distinct entries. Let $A$ consist of $r$ independent rows spanning their rational row space. The vector of the $x_i$ annihilates $A$. For every distinct pair $i,j$, the functional $e_i-e_j$ is outside the row space: its pairing with that vector is nonzero. Pick a nonzero rank-$r$ minor of $A$ (use 1 at rank zero) and one nonzero rank-$(r+1)$ minor of each matrix obtained by appending $e_i-e_j$. Let $D$ be the product of their absolute values. The progression rows have Euclidean norm $\sqrt6$ and the difference rows norm $\sqrt2$. Hadamard's inequality consequently gives
$$
 \log D\le r\log\sqrt6+\binom{m}{2}(r\log\sqrt6+\log\sqrt2)=O(t^3).
$$

Put $P=\lceil C t^3\rceil$ with an absolute constant chosen sufficiently large. Some prime $p\in[P,2P]$ does not divide $D$. Indeed the log-product of all primes in that interval is $(1+o(1))P$ by the prime number theorem, and the absolute constant also handles bounded $t$. Over $\mathbb F_p$ the selected rows still have rank $r$, and each pair difference remains outside their span. Every original progression row still belongs to the span: all its augmented $(r+1)$-minors vanish identically over the integers. [Selberg, *An elementary proof of the prime-number theorem*](https://doi.org/10.2307/1969455)

A uniform vector $z$ in $\ker_{\mathbb F_p}A$ has $\Pr(z_i=z_j)=1/p$ for each pair, since the difference functional is nonzero on the kernel. As $p>\binom{t}{2}$, some $z$ has all coordinates distinct. The map $x_i\mapsto z_i$ is then an injection into $\mathbb F_p$ taking each integer progression to a nonconstant modular progression. Extra progressions in the image cause no difficulty.

## Exact pair independence

In $\{1,\ldots,\lfloor p/2\rfloor\}$ choose an ordinary 3AP-free set of size $k=r_3(\lfloor p/2\rfloor)$. Its midpoint defects have absolute value less than $p$, so it is 3AP-free modulo $p$ as well. A uniformly random invertible affine image of this set in $\mathbb F_p$ includes each point with probability $d=k/p$ and each ordered pair of distinct points with probability $e=k(k-1)/(p(p-1))$, by double transitivity.

Independently keep the entire image with probability $w=e/d^2=p(k-1)/(k(p-1))$ and take the empty set otherwise. Now each point has inclusion probability $wd=(k-1)/(p-1)$, and each pair has probability $we=(wd)^2$. Pull this distribution back along the bag injection. All its outcomes are genuine independent subsets. To obtain one value across bags, thin the selected vertices independently to reach
$$
 s=\frac{r_3(\lfloor P/2\rfloor)-1}{2P}.
$$
The prime $p$ is allowed to vary between bags because $(k-1)/(p-1)\ge s$ for all of them. Thinning retains the exact product law on each pair. Use the same Bernoulli law for a singleton bag. Finally $s\gg r_3(P)/P$ by partitioning $[P]$ into at most three blocks of length $\lfloor P/2\rfloor$ and using $r_3(\lfloor P/2\rfloor)\ge2$. The elementary Behrend lower bound supplies the second estimate in the theorem. [Elsholtz, Hunter, Proske and Sauermann, introduction and stronger lower bound](https://arxiv.org/abs/2406.12290)

## Consequence for upper certificates on the interval

Write $N=2^j$. For every fixed $\beta>0$, if $\log t=o(j^{2\beta})$, then the relaxation has value at least $N\exp(-o(j^\beta))$. It cannot certify an upper bound $K N\exp(-c j^\beta)$ for fixed $K,c>0$. Thus fixed polylogarithmic bag size cannot yield any positive stretched-exponential exponent by such cuts. At $\beta=1/6$, a necessary scale is $\log t=\Omega((\log N)^{1/3})$ for an all-large-$N$ certificate of that order. This condition is necessary and does not assert sufficiency.

This result concerns sound joint distributions on all $t$-vertex bags with all one- and two-vertex marginals identified, including when two bags have a larger intersection. It does not equate their laws on three or more common vertices. Full local-distribution Sherali–Adams consistency at bag level $t$ imposes agreement on the whole intersection. Nor does the argument establish positivity of moment matrices indexed by degree-two monomials, which use moments through degree four. The cubic modeling loss prevents a claim that this pair-consistent relaxation always has the exact order $N r_3(t)/t$.
