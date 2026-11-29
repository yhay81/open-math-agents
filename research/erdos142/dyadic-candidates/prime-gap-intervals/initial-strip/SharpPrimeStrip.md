# Prime and fixed-gap plateaus with the shorter local threshold

For $k=p$ prime and all sufficiently large $p$, the conclusion and count in [DyadicColumn.md](DyadicColumn.md) hold for
$$
 0\le s\le c p\frac{(\log\log p)^6}{(\log p)^7}.
$$
The same width up to a constant depending on $g$ holds when $k=p+g$ and the gap $g$ is fixed. The constant implicit in the threshold for sufficiently large $p$ uses [Xylouris's quantitative Linnik theorem via the local rigidity lemma](ShortRigidity.md).

Write $w=\log p$, $R=\lceil C(w/\log w)^5\rceil$, fix a large absolute $K$, and take $T=\lfloor p/(Kw)\rfloor$. Let $D$ be the largest power of two at most $T/R$. Starting from $1$, use the powers of the largest power of two $B\le R$ lying at most $D$, and append $D$. It is permitted to insert an additional power of two between adjacent scales. All ratios are still powers of two at most $B$, and there are $O(w/\log w)$ levels. The top digit for translations $t\le T$ is at most $2R$. Initial slope cutoff $R$ already satisfies $2p/R<T/8$.

The levelwise label transfer proved in [RectangleRadix.md](RectangleRadix.md) yields
$$
 E_*\ll (w/\log w)(R\lambda+p/R)+RD,
 \qquad \lambda=|A|-p+2 .
$$
It bounds the sum of the translation defects over all original labels, uniformly for each $1\le t\le T$, and every prefix comparison with the original labels is also $O(E_*)$. Here $RD\le T$. For $\lambda\le s+1$, first choosing $K$ large and then $c$ small makes the bound smaller than any prescribed constant times $p/w$. The capacity argument for labels with $|W_L|\le T/2$ removes all slopes below $p$.

We provide the final matching at a modulus comparable with $D$; a much larger final modulus would incur an excessive short-run cost. Set $P=p/D$, $M=P^{2/3}$, and insert as an additional scale the largest power of two $d_0\le D/(4M)$. All parameters tend to infinity and $M=o(R)$ because $P=O_K(Rw)$ and $R/w^2\to\infty$. Put $x=(p-1)/d_0$ and $F(z)=x/z$. On $[5M/4,7M/4]$ its derivative moves by a positive constant multiple of $x/M^2\asymp P/M\to\infty$. Choose $z_0$ there with $F'(z_0)\equiv1/8\pmod1$, and set $n=\lceil z_0\rceil$. For $0\le i\le7$ one has
$$
 F(n+i)=F(n)+i F'(z_0)+O(x/M^3),\qquad x/M^3=O(P/M^2)=o(1).
$$
At least one of the eight ideal fractional parts lies in $[1/16,3/16]$. Thus some $m\in[M,2M]$ has $0<\{x/m\}<1/4$. Take $d=d_0m$; it is comparable with $D$, is smaller than $D$, and $(p-1)\bmod d<d/4$. Also $\lambda=o(d)$, because $s/D=O_K(\log w/w)$. There are fewer than $d/2$ nonsingleton complete blocks over the $d$ residues.

Compare the slope-$p$ sites from the $d_0$-runs to the long $d$-runs. As in [DyadicColumn.md](DyadicColumn.md), differential slopes have spacing $dpf$ with $f\gg p$, the number of run-interval intersections is $O(m\lambda+d)$, and short runs cost $O(R(\lambda+d))$. Since $m\le R$ and $d\le D$, the unmatched mass is $O(E_*)$. For a column without matched points in at least a quarter of the residue classes, shifting by $1\le t\le T$ crosses into the unmatched region at least $(1/4-d/T)T$ times per point. Thus all but $O(E_*)$ sites lie in columns having more than $3d/4$ matched residues. Any two of these columns share a residue without a nonsingleton block and therefore coincide. Fewer than $p/(50\log p)$ sites lie outside this column, so the prime-step test forces it to be complete. The known construction and enumeration conclude the proof.

For fixed positive $g$, use the same parameters with constants in $K,c$ depending on $g$. For an initial slope $e>p$, some prime divisor $q$ of $e$ satisfies $R<q\le\sqrt k$, and the capacity bound $\lambda+p/q+q<T/2$ removes it. For the final comparison every other slope is coprime to $p$ since $k<2p$. Choose the constants for off-column mass less than $p/(50g\log p)$ and use the interior-site prime test. The resulting plateau equals $k+s-3$ for $s\ge1$ and has the classification and, for $s\le g$, the count given in the composite theorem.
