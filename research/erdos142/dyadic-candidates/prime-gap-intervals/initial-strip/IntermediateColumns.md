# Row uniformity of a narrow band of physical columns

Let $p$ be prime, $k=p+g$ with $g\ge0$ fixed, $0\le s\le p$, $N=p(k-1)+s$. Suppose $A\subset[0,N)$ hits every $k$-term progression. Write $T=|A|-p+2\ge1$. For $v\in A$, put $i=\lfloor v/k\rfloor$, and write $\langle u\rangle$ for the representative of $u\pmod1$ in $[-1/2,1/2)$. Let $H>0$, $h=H/p$, and fix a smooth compactly supported test $\psi$ on $\mathbb R$. For every real circle centre $c$, set
$$
 u_v=h^{-1}\langle v/p-c\rangle .
$$
This measures the displacement of a physical column from $c$ in units of $H$ ordinary columns. For $B\ge B_0$, $B^2 H/p\le c_\psi$, $B T/p\le1/10$, and $p$ sufficiently large with $2B<p$, every $\phi:[0,1]\to\mathbb R$ with $\|\phi\|_\infty+\operatorname{Lip}(\phi)\le1$ satisfies
$$
 \left|\frac1p\sum_{v\in A}\left(\phi(i/p)-\int_0^1\phi\right)\psi(u_v)\right|
 \ll_{g,\psi} B^2 T/H+(\log B)/B+(B+T)/p . \tag{1}
$$
The constant $c_\psi>0$ only ensures separation of the supports below. This finite estimate is uniform in $A$, $s$, and the moving centre. In particular, whenever $T\ll H\ll p$ with both ratios tending to zero in the appropriate direction ($T/H,H/p\to0$), choose $B$ comparable to $\min((H/T)^{1/3},c_\psi'\sqrt{p/H})$. The error tends to zero and $BT/p\to0$. Every vague subsequential limit of the measures $(1/p)\sum_{v\in A}\delta_{(i/p,u_v)}$ on $[0,1]\times\mathbb R$ is $dx\otimes\sigma$ for a subprobability $\sigma$ on $\mathbb R$. This conclusion includes the occupied part of the band if additional mass escapes to infinity. It follows from (1) by testing products and using uniform approximation on compacts. At a discontinuity of a sharp interval test for $u_v$, the smooth statement alone does not control on which side of its boundary a concentrating atom falls.

## Arithmetic comparison of adjacent row cells

Put $e(u)=\exp(2\pi i u)$. Let $b\in[B,2B]$ be prime and $d=\lfloor p/b\rfloor$, $r=p-bd$. Since $b<p$ and $p$ is prime, $1\le r<b$; thus all $bd$ rows under consideration are full $k$-blocks. Use cells $C_j$ comprising the rows $jd\le i<(j+1)d$ for $0\le j<b$. Each contains at most $d+T$ selected sites, as at least $p-1-d$ ordinary full rows outside it require hits. The last at most $r$ rows contain at most $r+T$ hits.

For an integer $L$ and $0\le j<b-1$, the difference between the sums of $e(Lv/d)$ in corresponding prefixes of $C_j$ and $C_{j+1}$ has absolute value at most $2T$. Indeed these prefixes have the same length $sk$ for $0\le s\le d$, and their starts differ by $dk$. Their histogram difference modulo $d$ equals that of the two entire length-$dk$ windows starting at $jdk$ and $(jd+s)k$. Each such window has one compulsory hit in every residue and at most $d+T$ hits, using disjoint ordinary $k$-blocks in its complement. The estimate holds even when $d\mid L$.

Write $v=ki+a$, $0\le a<k$, and use a representative $c\in[0,1)$. Multiply the prefix-difference sequence by the row-dependent phase $e(-L(ri+pc)/d)$. This phase is unchanged when $i$ is replaced by $i+d$. On a cell its total variation is at most $2\pi |L|r$. Summation by parts bounds the resulting difference between the two complete cell sums of $e(L(a+gi-pc)/d)$ by $O(T(1+b|L|))$. Since $p=bd+r$,
$$
 \left|1/d-b/p\right|=r/(pd),\qquad |a+gi-pc|=O_g(p).
$$
On each cell the change in the sum from replacing this character by $e(bL(v/p-c))$ is bounded by $O_g((d+T)|L|r/d)=O_g(b|L|)$, since $BT/p\le1/10$ gives $T\ll d$. These replacements are valid for arbitrarily large $|L|$ as upper bounds. Thus for $M_j(L)=\sum_{v\in C_j\cap A}e(bL(v/p-c))$,
$$ |M_j(L)-M_{j+1}(L)|\ll_g T(1+b|L|). \tag{2} $$

## Removing auxiliary translated bands

Write $K>0$ for a fixed bound on $|u|$ in the support of $\psi$. The periodized band $f_h(z)=\sum_{n\in\mathbb Z}\psi((z+n)/h)$ agrees with $\psi(\langle z\rangle/h)$ for $Kh<1/2$. Temporarily replace $f_h$ by its $b$ translated copies
$$ F_b(z)=\sum_{a=0}^{b-1} f_h(z-a/b). $$
Their supports are pairwise disjoint for the parameters under consideration, so $\|F_b\|_\infty\le\|\psi\|_\infty$. Its nonzero-frequency indices lie in $b\mathbb Z$, and its coefficient at $bL$ is $bh\widehat\psi(bhL)$, with the real-line Fourier transform. Rapid decay and $bh\le1$ give
$$
 \sum_L |bh\widehat\psi(bhL)|\ll_\psi1,\qquad
 \sum_L|L|\,|bh\widehat\psi(bhL)|\ll_\psi (bh)^{-1}.
$$
By (2), the difference between the masses $m_j=(1/p)\sum_{v\in C_j\cap A}F_b(v/p-c)$ of consecutive cells is at most $C_{g,\psi}T/H$. Replacing each mass by their common average has total error $O_{g,\psi}(b^2 T/H)$. The horizontal coordinate in each cell differs from its left endpoint by at most $1/b$. Also $|jd/p-j/b|\le b/p$ and the $b$ equally spaced points give a Riemann-sum error $O(1/b)$ for $\phi$. Finally, the tail cells of at most $r$ rows have normalized mass $O_\psi((b+T)/p)$. These estimates give (1) for the sum with $F_b$, with $1/b$ in place of $(\log B)/B$.

For each prime $b\in[B,2B]$ the extra bands are centred at the nonzero elements $a/b$ for $1\le a<b$. All these centres for all the primes are distinct, with mutual circle distances at least $1/(4B^2)$. Taking $c_\psi$ sufficiently small ensures the extra supports are disjoint across the whole family. Averaging over the $\gg B/\log B$ eligible primes, some $b$ has at most $O((p+T)\log B/B)$ sites in its extra supports. Removing those bands in the normalized estimate costs $O_\psi((\log B)/B)$ since $T\le p$. This proves (1).
