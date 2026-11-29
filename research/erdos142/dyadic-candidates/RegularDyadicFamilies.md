# Near-maximum uniform fractional covers on powers of two

Fix $k\ge3$. Let $b_k(N)$ be the largest integer $L$ for which one can choose a random $k$-term-progression-free **$L$-element** subset of $[1,N]$ such that every integer has exactly the same probability $L/N$ of being selected. Equivalently, there is a finite multiset of $L$-element progression-free sets with the same number of occurrences of every integer. Plainly $b_k(N)\le r_k(N)$. For $N=2^j$,
$$b_k(2^j)=(1+o(1))r_k(2^j)$$
on a set of exponents $j$ of natural density one. This gives an alternative extremal quantity with matching leading constant on these powers of two. The absolute size of either quantity is unknown. In particular every nonnegative weight distribution on $[1,N]$ with sum one has a free set of this fixed size and of weight at least $b_k(N)/N$. The same family works for every choice of weights.

## A finite bound from three dyadic sizes

Write $m\mid N\mid M$, $m\le N\le M$, $r=r_k$, and $K=M-N+1$. Choose a maximum set $A$ in $[1,M]$. For each $0\le s<K$ take the window $W_s=(A-s)\cap[1,N]$. All windows have at least
$$s_0=r(M)-\left((M-N)/m+2\right)r(m)$$
points. Indeed the complement of a window consists of at most two intervals whose total length is $M-N$; partition each into intervals of length at most $m$. Each $i\in[1,N]$ occurs in $d_i$ of these windows, where
$$r(M)-2r(N)\le d_i\le r(M).$$
The starting positions trace the interval $[i,i+K-1]$ inside $[1,M]$. The excluded prefix and suffix each have length at most $N-1$.

If $d=\min_i d_i>0$ and $s_0>0$, weight each occurrence of $i$ in each window by $q_i=d/d_i$. All coordinates now have equal total weight $d$. Every window has mass $S_s=\sum_{i\in W_s}q_i\ge s_0d/r(M)$. Take $L=\lfloor s_0d/r(M)\rfloor$ provided $L>0$. Choose window $s$ with probability $S_s/(Nd)$. Within this window choose exactly $L$ points, with conditional inclusion probability $Lq_i/S_s$ for $i\in W_s$. These values lie in $[0,1]$ and sum to $L$. To realize them, concatenate half-open intervals of their respective lengths inside $[0,L)$, choose one uniform $u\in[0,1)$, and retain the intervals hit by $u,u+1,\ldots,u+L-1$. Each interval is hit at most once and has its prescribed inclusion probability. Summing over windows gives each $i$ probability exactly $L/N$. All probabilities are rational and have finite support, so a finite multiset realizes the law. In particular
$$b_k(N)\ge \left\lfloor\left(r(M)-((M-N)/m+2)r(m)\right)\left(1-2r(N)/r(M)\right)\right\rfloor$$
when the two factors are positive. A crude bound valid at every dyadic scale $N\ge2$ is $b_k(N)\ge r_k(N/2)\ge r_k(N)/2$: embed an extremizer on a half-interval into $\mathbb Z/N\mathbb Z$ and take all cyclic translates. In its support every modular midpoint identity of successive terms is an integer identity. Thus a nonzero cyclic progression there would give an ordinary progression, possibly reversed.

## A uniform average bound, controlled by the true density deficit

Put $r_j=r(2^j)$, $b_j=b_k(2^j)$, $D(j)=\log(2^j/r_j)$ and $e_i=2r_i-r_{i+1}\ge0$. There is an elementary absolute bound
$$r_j-b_j\le 2\sum_{i=0}^j e_i.\tag{1}$$
In particular, in **every** interval of $T\ge1$ consecutive nonnegative exponents,
$$\sum_{j=c}^{c+T-1}\left(1-\frac{b_j}{r_j}\right)\le 20\big(D(T)+\log 2\big).\tag{2}$$
The constants are uniform over all $k\ge3$.

For (1), specialize the sliding windows to $M=2N$. Put $P_0=r_0$ and $P_j=r_{j-1}+P_{j-1}$. The two complementary intervals of lengths $a,N-a$ cost at most $P_j$ together. Indeed swap them so $a\le N/2$, split the longer one at a distance $N/2$, and use the claim at $N/2$ for the two remaining lengths. At $N=1$ the bound holds. Each length-$N$ window thus has at least $s_0=r_{j+1}-P_j$ points. Use just the $N$ starting positions $s=0,\ldots,N-1$. Each column degree $d_i$ now counts the points in the length-$N$ window starting at $i$, so $s_0\le d_i\le r_j$. The same reweighting proof gives $b_j\ge\lfloor s_0^2/r_j\rfloor\ge2s_0-r_j$ when $s_0>0$. The last bound is an integer and follows by completing the square. The recurrence telescopes to $P_j-r_j=\sum_{i<j}e_i$, hence $s_0=r_j-\sum_{i\le j}e_i$. Expanding the square gives (1), which is also immediate if $s_0\le0$.

For (2), the elementary no-carry product gives $r_{i+t}\ge r_i\,r_{t-1}$ for $t\ge1$. In base four, words of length $h$ in the digits zero and one give $2^h$ three-free numbers below $4^h$, so $r_j\ge2^{\lfloor j/2\rfloor}$. Set $K_0=1$ and $K_t=1/r_{t-1}$ for $t\ge1$. Then $\sum K_t\le5$. Also $e_i/r_i=2(1-e^{-[D(i+1)-D(i)]})\le2[D(i+1)-D(i)]$. In any block of length at most $T$, the sum of these increments of $D$ is at most $D(T)+\log 2$ by the same product bound. Divide (1) by $r_j$ and write $i=j-t$. Bound $r_i/r_j$ by $K_t$ and sum first across the consecutive nonnegative $i$ for each $t$. This gives (2). [No-carry product inequality](Density.md)

For fixed $k$ and $u=\lceil\log_2 k\rceil$, the Rankin–O'Bryant bound is $D(T)=O_k(T^{1/u})$. The mean relative gap in every such block is therefore $O_k(T^{-(1-1/u)})$. In particular on dyadic blocks of exponents of length $T$, the proportion of gaps larger than $T^{-a}$ is $O_k(T^{-(1-1/u-a)})$ for every $0<a<1-1/u$. This supplies the asserted single set of exponents of natural density one and also quantifies the exceptional positions in arbitrarily translated blocks. [Published density bounds and dyadic growth](TypicalDyadicGrowth.md)

If $\chi_f(N)$ denotes the fractional chromatic number of the $k$-progression hypergraph of $[1,N]$, summing the cover inequalities gives $N/r_k(N)\le\chi_f(N)$. The regular fixed-size law gives $\chi_f(N)\le N/b_k(N)$. Hence the fractional chromatic number also has a matching leading constant $\chi_f(2^j)\sim 2^j/r_k(2^j)$ on these scales, even when every member of the constructed cover must have the same near-maximum size. The sum over a block of the relative excess $\chi_f(2^j)r_j/2^j-1$ is bounded by twice the right side of (2), since $b_j\ge r_j/2$. The binary interval bound, the exact telescoping sum and the final transfer from a finite window bound passed Lean 4.33.1 with the three standard axioms. The construction of the random family and the asymptotic applications use the paper argument above. [Finite Lean lemmas](RegularDyadicSplit.lean)


## Uniformly over all integer lengths in a dyadic shell

The block-average result also bounds the largest relative gap in each entire interval $2^j\le n\le 2^{j+1}$. Put $R=2^j$, $\alpha=r_j/R$ and $E_j=P_j-r_j=\sum_{i<j}e_i$. Divide any length $n$ into full $R$-blocks and a binary remainder. Since $r_i\ge2^i\alpha$ for $i<j$, the sum of all possible errors in the remainder is at most $\sum_{i<j}(r_i-2^i\alpha)=E_j+\alpha-r_0\le E_j$. Thus $r(n)\le n\alpha+E_j$. For $n\le4R$ the complementary interval gives $r(n)\ge n\alpha-(4r_j-r_{j+2})-E_j$. In the $n$ symmetric length-$n$ windows from an extremizer at $2n$ this gives minimum size and degree at least $s=r(2n)-n\alpha-2E_j$. The same rounding gives $r(n)-b_k(n)\le 2(r(n)-s)\le 2(4r_j-r_{j+2}+4E_j)$. Here a negative $s$ makes the inequality immediate. Since $4r_j-r_{j+2}=2e_j+e_{j+1}$ and $r(n)\ge r_j$, summing the supremum of the relative gap over $T$ consecutive shells still costs only $O(1+D(T))$. For odd $n$ the universal half-size bound holds by embedding $[1,\lceil n/2\rceil]$ into the cyclic group of order $n$, so the fractional chromatic conclusion extends over the same shells.

## Exact values for short dyadic intervals

Each entry lists $b_k(N)$ followed by $r_k(N)$ in parentheses. In particular, at 32 for three terms neither the largest sets nor sets one point smaller can form a balanced family.

| $N$ | $k=3$ | $k=4$ | $k=5$ | $k=6$ |
|---:|---:|---:|---:|---:|
| 2 | 2 (2) | 2 (2) | 2 (2) | 2 (2) |
| 4 | 2 (3) | 3 (3) | 4 (4) | 4 (4) |
| 8 | 4 (4) | 5 (6) | 6 (7) | 6 (7) |
| 16 | 7 (8) | 9 (10) | 12 (13) | 12 (13) |
| 32 | 11 (13) | 17 (18) | 21 (22) | 23 (24) |

The lower certificates assign positive integer multiplicities to a short list of masks and their reflections. The upper certificates give integer weights on reflected coordinate pairs: every free mask at the claimed infeasible size has nonnegative weighted sum, whereas uniform coverage would have negative total. The verifier enumerates all such masks and also excludes $r_k(N)+1$. It replays all 20 pairs with integer arithmetic. [Certificates](dyadic-regular-families/certificates.json) · [Replay](dyadic-regular-families/verify.py) · [Exhaustive mask generator](dyadic-regular-families/regular_families_enum.cpp)

## The worst $m$-point subset of a bounded interval

Let $h(N,m,k)$ be the minimum, over $m$-element subsets $X\subseteq[1,N]$, of the maximum size of a $k$-free subset of $X$. Abbott, Liu and Riddell studied this function for bounded intervals. The regular law gives $h(N,m,k)\ge m b_k(N)/N$ by averaging $|X\cap I|$, whereas choosing $X=[1,m]$ gives $h(N,m,k)\le r_k(m)$. On typical dyadic windows as above and in the dyadic growth result, uniformly for $N=2^j$ and $2^{j-w_j}\le m\le2^j$ with $w_j=j^{1-1/\lceil\log_2 k\rceil}/(2\log(2+j))$, the two bounds are asymptotically equal. Indeed the centered growth window gives $r_k(m)/m\sim r_k(N)/N$ at all these integer lengths, using the spare half of the window for the integer-length comparison. In this regime an interval is an asymptotic minimizer among $m$-subsets of $[1,N]$. [Abbott, Liu and Riddell, *On sets of integers not containing arithmetic progressions of prescribed length*](https://doi.org/10.1017/S144678870001990X) · [Integer lengths inside a typical window](TypicalDyadicGrowth.md)

For prime progression length there is an exact uniform-family formula up to $p(p-1)+1$. On 128 sites there is a balanced five-free family of size 70. [Residue construction and exact witnesses](regular-residues/README.md)
