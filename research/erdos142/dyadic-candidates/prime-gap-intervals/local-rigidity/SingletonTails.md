# Extending the transversal enumeration to a terminal segment

Let $n>M\ge1$, $0\le s<n$, and let $H_s(n,M)$ count the $M$-point hitting sets for $n$-term progressions in $[0,nM+s)$. Write $L=L_M$. Every hitting set counted here places exactly one point $x_i=in+a_i$ in each of the original full blocks and none in the new tail. The unrestricted sets at $s=0$, and the group $\mathcal G_M$ of residue permutations of order $G_M$, are described in [the exact enumeration](SingletonEnumeration.md).

## Tails with no additional progression difference

For $0\le s\le n-M-1$ the only possible differences are $1,\ldots,M$. A previously valid hitting set continues to work exactly when $a_{M-1}\ge s$. If this fails, the final $n$ consecutive sites have no hit. If it holds, all offsets stay at least $s$. For each $d\le M$, its final hit in each residue is in one of the last $d$ blocks, hence is at least $(M-d)n+s$. The last unhit segment of its residue contains fewer than $n$ sites. Earlier hits and their gaps are unchanged.

The new formula for this region uses the same residue maps $\Phi\in\mathcal G_M$. Put $w=n-s$, let $u_i$ be the representative of $\Phi(i)-in-s$ in $[0,L)$, and define

$$b=\#\{i<M-1:u_i<u_{i+1}\},\qquad K=\left\lfloor\frac{w-1-u_0}{L}\right\rfloor.$$

Subtract $s$ from all offsets and count their monotone lifts as before. The exact result is

$$ H_s(n,M)=\sum_{\Phi\in\mathcal G_M}\binom{K-b+M}{M}.$$

For fixed residues of $n$ and $s$ modulo $L$ this is a polynomial in $w=n-s$ of degree $M$ with leading coefficient $G_M/(M!L^M)$. Uniformly for $w\ge4ML$,

$$ H_s(n,M)=\frac{G_M}{M!}\left(\frac{n-s}{L}\right)^M\exp\!\big(O(M^2L/(n-s))\big). $$

## The last $M$ possible tail lengths

For $n-M\le s\le n-1$ write $w=n-s\in[1,M]$ and $D=M+1$. The new difference $D$ now occurs. The ambient length is exactly $(n-1)D+(D-w)$. Thus precisely the residues $0,\ldots,D-w-1$ give an $n$-term progression of this difference, one whole progression in each such residue. Differences larger than $D$ cannot occur because $M<n$ and $s<n$.

This gives an exact formula on these remaining strips. Sum over every weakly decreasing integer word $w>b_0\ge\cdots\ge b_{M-1}\ge0$ and put $y_i=(i+1)n-w+b_i$. Count the word once if both of the following hold:

1. For each $d\le M$, every window of $d$ consecutive $y_i$ represents all residues modulo $d$.
2. All residues $0,\ldots,D-w-1$ occur among the $y_i$ modulo $D$.

Indeed $y_i=in+s+b_i$, so the words give exactly the possible offsets that pass the step-one boundary test. Condition 1 is necessary and, with the terminal bound, sufficient for the steps up to $M$. Condition 2 is exactly the check for step $D$. The answer for each fixed $w$ depends only on $n\bmod L_{M+1}$ and involves $\binom{w+M-1}{M}$ words independently of $n$. This supplies all exceptional tail lengths, including $s=n-1$, where there is just one word.

## A limiting law for the length of a possible extension

Choose an $M$-point hitting set uniformly from those on $[0,nM)$. Let $S$ denote the maximum tail length in $[0,n-1]$ that can be appended without changing its selected sites. For $M\to\infty$ with $M^2 L_M=o(n)$,

$$\frac{M}{n}S\ \xrightarrow{\ \mathrm d\ }\ \operatorname{Exp}(1).$$

For a fixed real $t\ge0$, set $s=\lceil tn/M\rceil$. For large $M$ this belongs to the first region. Since the hitting-set property is nested under appending sites, $\Pr(S\ge s)=H_s(n,M)/H_0(n,M)$. The uniform estimates make the ratio $(1-s/n)^M(1+o(1))\to e^{-t}$. This proves the distributional limit. It includes every $M\sim c\log n$ with fixed $0<c<1$.
