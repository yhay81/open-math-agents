# Dyadic intervals with a growing progression length

Write $r_k(N)$ for the largest size of a subset of $[1,N]$ avoiding arithmetic progressions of length $k$ and positive common difference. At $N=2^j$ we obtain the following bounds for the extremal number itself.

| Progression length | Consequence |
|---|---|
| $k_j\sim c j/\log_2 j$ with constant $c>0$ | $e^{-1/c}\le\liminf r_{k_j}(2^j)/2^j\le\limsup r_{k_j}(2^j)/2^j\le1$ |
| $k_j\log k_j/j\to\infty$ | $r_{k_j}(2^j)\sim2^j$ |

Thus at the first scale the lower and upper bounds have the same order, and in the second range they have the same leading constant. Both statements let the progression length vary. For each fixed $k\ge3$, Szemerédi's theorem instead gives $r_k(N)=o(N)$. The lower construction uses the classical prime-radix idea of Szekeres. The joint-limit observations below are consequences of this construction. [Erdős and Turán, *On some sequences of integers* (1936)](https://www.renyi.hu/~p_erdos/1936-05.pdf)

Brown and Freedman proved the second range explicitly in Corollary 1 and obtained a prime-length version of the first range in Theorem 3. Sawin also described the half-density specialization. We include the finite inequality with its Lean proof and the construction of one infinite set with ordinary density. [Brown and Freedman (1989)](https://www.sfu.ca/~vjungic/tbrown/tom-38.pdf) · [Sawin (2022)](https://mathoverflow.net/a/419315) · [Lean certificate for the finite inequality](RadixDensity.lean)

## A finite inequality

Choose a prime $p\le k$ and an integer $t\ge0$ such that $N\le(k-1)p^t$. Then
$$p^t r_k(N)\ge N(p-1)^t.$$
Indeed, use residues modulo $p^t$ having no digit $p-1$ among their $t$ base-$p$ digits. A progression of $k$ residues in this set has step divisible by $p^t$. Otherwise, after dividing out the highest power of $p$ dividing the step, its first varying digit runs through every residue within the first $p$ terms. In the interval $[1,N]$ every genuine $k$-term progression has step at most $(N-1)/(k-1)<p^t$. Every translate of the residue set therefore pulls back to a $k$-free subset of the interval. The mean size over the $p^t$ translates is $N(1-1/p)^t$. The maximizing translate attains at least the mean. Omitting zero instead of $p-1$ yields a translate of the same digit alphabet.

Take $p$ to be the largest prime at most $k_j$. The prime number theorem gives $p/k_j\to1$. Choose $t=\max(0,\lceil\log_p(2^j/(k_j-1))\rceil)$. In the first range, $t/p\to1/c$ and $t/p^2\to0$. In the second, $t/p\to0$. The upper bound in the table is $r_{k_j}(2^j)\le2^j$.

## One infinite set for each prescribed positive density

For each fixed $c>0$ there is a single set $A\subset\mathbb N$ of natural density $e^{-1/c}$ such that the longest progression in $A\cap[1,N]$ has length asymptotic to $c\log N/\log\log N$. This is an explicit construction with that growth rate, with no extremal assertion about all sets of that density.

Start sufficiently far along the dyadic blocks $[2^j,2^{j+1})$. Let $p_j$ be the largest prime at most $cj/\log_2 j$, so it is eventually nondecreasing, with $p_{j-1}/p_j\to1$. Leave the first $g_j=\lceil 2^{j+1}/(p_j-1)\rceil$ sites of the block empty. From the next site, put into $A$ the offsets whose base-$p_j$ digits omit $p_j-1$. A progression of length $p_j$ with last term in the block has step at most $2^{j+1}/(p_j-1)$. It cannot jump across the empty run, and the digit argument excludes it within the block. The first $p_j-1$ retained sites are consecutive. For any sufficiently large $N$ in block $j$, the maximum length therefore lies between $p_{j-1}-1$ and $p_j-1$. For the upper bound on a progression ending in an earlier block, take its final $p_i$ terms, where $i$ is the block of its last term.

Here is a prefix count proving natural density, including cuts through the middle of a block. For $p=p_j$ and $L\ge1$, count accepted offsets in $[0,L)$. Set $t=\lceil\log_p L\rceil$. In $[0,p^t)$, couple each unrestricted digit $U$ to $\lfloor(p-1)V\rfloor\le U=\lfloor pV\rfloor$ with independent continuous uniforms $V$ for the digit positions. The restricted integer is at most the unrestricted integer, hence at least a fraction $L/p^t$ of the $(p-1)^t$ restricted integers lie below $L$. This gives the lower bound $L(1-1/p)^t$. For $t\ge2$, enforce just the lowest $t-2$ digits and cover $[0,L)$ by complete periods of size $p^{t-2}$. This gives the upper bound $(L+p^{t-2})(1-1/p)^{t-2}$. Since $p^{t-2}\le L/p$, the bounds differ by a factor $1+O(1/p)$.

For $\epsilon 2^j\le L\le2^j$ the ratio $t/p_j$ tends to $1/c$ uniformly for each fixed $\epsilon>0$. Shorter prefixes contribute at most $\epsilon 2^j$ in absolute error and each discarded initial run has length $o(2^j)$. Thus each full block and every prefix have discrepancy $o(2^j)$ relative to density $e^{-1/c}$. Summing the discrepancies over the preceding geometric blocks gives $o(N)$.

For example $c=1/\log 2$ gives natural density $1/2$ with longest progression asymptotic to $(\log N)/(\log 2\log\log N)$, with natural logarithms in that expression.
