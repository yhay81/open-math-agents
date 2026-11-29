# The period of the extremal counting quasi-polynomial

Let $P_M$ denote the least positive quasi-period of $H(n,M)$, defined in [the enumeration](SingletonEnumeration.md). Let $L=\operatorname{lcm}(1,\ldots,M)$ and $R=\operatorname{rad}(L)=\prod_{p\le M}p$. For $M\ge2$,

$$\gcd\big(L,R(M-1)\big)\ \mid\ P_M\ \mid\ L.$$

In particular $\log P_M\sim M$. The coefficient of $n^{M-1}$ has least period *exactly* $R$. The coefficient of $n^{M-2}$ can force a higher prime power. Full period $L$ holds for $M\le10$; for $M\le6$ the included program determines the least periods of all coefficient functions. The bounds here do not settle $P_M=L$ for general $M$.

The polynomial for each residue class is unique. Extending its coefficients periodically to all integers, $P_M$ is the least common multiple of their individual periods. In particular $P_M\mid L$.

## The first nonconstant coefficient

Choose $\Phi$ uniformly among the $G_M$ congruence-preserving permutations modulo $L$. For every $i$, the pair $\big(\Phi(i),\Phi(i+1)-\Phi(i)\big)$ is uniform on the Cartesian product of all residues and the units. Its second component must be a unit. Composing $\Phi$ with any invertible affine map of the image acts transitively on all the indicated pairs, proving uniformity.

For residue $r=n\bmod L$, define $\alpha_r=\Pr(u_i<u_{i+1})$ for the successive offset residues of the enumeration. Write $D$ for a uniform unit modulo $L$. Conditional on $D$, the first offset is uniform and the cyclic increment to the second is $z=(D-r)\bmod L$. Thus the conditional ascent probability is zero for $z=0$ and $1-z/L$ otherwise. Increasing $r$ by one gives

$$\alpha_{r+1}-\alpha_r=\frac1L-\frac{\mathbf1_{\gcd(r+1,L)=1}}{\varphi(L)}.$$

Consequently the difference sequence has least period $R$. To see the lower bound, if a shift $v$ is nonzero modulo some $p\mid L$, choose a unit $x$ congruent to $-v$ modulo $p$ by the Chinese remainder theorem. Then $x+v$ is a nonunit. Conversely the unit indicator has period $R$. Its mean over one such period is $\varphi(L)/L$, so summing the displayed differences proves that $\alpha$ itself has period $R$, and hence least period $R$.

The upper lift bound $K=\lfloor(n-1-u_0)/L\rfloor$ has expectation $n/L-1$ because $u_0$ is uniform. The mean number of ascents is $(M-1)\alpha_r$. Expanding the binomial coefficient in the exact formula, the coefficient of $n^{M-1}$ is

$$\frac{G_M M(M-1)}{M!L^{M-1}}\left(\frac12-\alpha_r\right).$$

This proves $R\mid P_M$. Since $\log R\sim M$ and $\log L\sim M$, it also proves the stated growth of the true period.

## The next coefficient can see prime powers

Restrict $n$ to multiples of $R$. Then the family of *offset* residue words $a_i\bmod L$ is precisely the family $(\Phi(i))_{i<M}$ and is independent of $n$. Indeed, subtracting $ni$ from a tree isometry preserves every truncated prime valuation of a difference: at $p\mid L$, $n(i-j)$ is divisible by one higher power of $p$ than $i-j$. The inverse change adds $ni$.

Factor out the free action of translating the image modulo $L$ by taking $\Phi(0)=0$. For one such shape, let $d_i=(\Phi(i)-\Phi(i+1))\bmod L$ be its least nonnegative adjacent drop and $S=\sum_{i<M-1}d_i$. Every actual drop is $d_i+Lz_i$ with $z_i\ge0$. For a total drop $S+L\sum z_i$ the starting offset can now be chosen in exactly $(n-S-L\sum z_i)_+$ ways. Put $x=(n-S)/L$, $h=\lfloor x\rfloor$ and $t=\{x\}$. For $n$ sufficiently large, summing over $\sum z_i$ gives the shape's contribution as

$$L\left[\binom{h+M-1}{M}+t\binom{h+M-1}{M-1}\right] = L\big[(1-t)Q(x-t)+tQ(x+1-t)\big],\qquad Q(x)=\binom{x+M-1}{M}.$$

Taylor expansion of this polynomial shows that the coefficient of degree $M-2$ in $n$ has a constant part from $LQ(x)$ and a part proportional to $t(1-t)$ with a nonzero constant factor independent of the shape. Thus, on multiples of $R$, its varying part is proportional to the sum over shapes of $B_2(\{(n-S)/L\})$, where $B_2(v)=v^2-v+1/6$.

Put $g=\gcd(M-1,L)$ and $l=L/g$. Since $S\equiv-\Phi(M-1)\pmod L$, its residue runs uniformly over $g$ times the units modulo $l$. The shape's isometry fixes zero and preserves every truncated valuation. Postmultiplication by units acts transitively on these image values. Consequently, up to a nonzero constant factor, the varying part is

$$F(n/L)=\sum_{u\bmod l,\ (u,l)=1}B_2(\{n/L-u/l\})=\sum_{d\mid l}\frac{\mu(l/d)}d\,B_2(\{dn/L\}).$$

The last equality is inclusion–exclusion and $\sum_{j=0}^{d-1}B_2(\{x-j/d\})=d^{-1}B_2(\{dx\})$, which follows by summing a quadratic over the $d$ equal subintervals.

Fix $p^a\Vert L$ and $b=\min(a,1+v_p(M-1))$. For $b\ge2$ suppose $v_p(P_M)<b$. Then $h_*=L/p^k$ with $k=a-b+1$ is a multiple of both $P_M$ and $R$. In particular the values of $F$ at $j/p^k$, $0\le j<p^k$, must all equal $F(0)$. Their mean yields a contradiction. If $v_p(l)=k$, a divisor term with nonzero Möbius coefficient has $p$-valuation $k$ or $k-1$. In the former case the averaged Bernoulli value is $B_2(0)$, and in the latter it is $B_2(0)/p^2$. The sum of the coefficients of the latter terms is

$$-p^{-(k-1)}\sum_{v\mid l/p^k}\frac{\mu((l/p^k)/v)}v\ne0,$$

since the divisor sum factors into nonzero factors $q^{-e}-q^{-(e-1)}$ over $q^e\Vert l/p^k$. The only other case is $v_p(l)=0$ and $k=1$. Then every divisor term has averaged Bernoulli value $B_2(0)/p^2$, and its total coefficient is again a nonzero product. In either case the mean differs from $F(0)$. Hence $p^b\mid P_M$. The case $b=1$ follows from the preceding coefficient. Taking all prime factors gives the claimed divisibility.

## Finite values

The rows below list the least periods of the coefficient functions from degree $M$ down to degree zero. They were obtained by collecting integer polynomial coefficients in each residue, with the common denominator $M!L^M$.

| $M$ | $L$ | Least periods by descending degree |
|---:|---:|---|
| 1 | 1 | 1, 1 |
| 2 | 2 | 1, 2, 2 |
| 3 | 6 | 1, 6, 6, 6 |
| 4 | 12 | 1, 6, 6, 12, 12 |
| 5 | 60 | 1, 30, 60, 60, 60, 60 |
| 6 | 60 | 1, 30, 30, 60, 60, 60, 60 |

For $M=7$, $L=420$, $R=210$ and $\gcd(420,210\cdot6)=420$, so the least period is 420 by the general argument.


For $M=8,9,10$, `period_probe.cpp` computes exactly the evaluations below in the field of order $1,000,000,007$. These eliminate the remaining possible periods $L/p$ after the divisibility theorem above. It enumerates all normalized residue permutations with $\Phi(0)=0$, sums their gap shapes by $S$, and evaluates the displayed linear interpolation polynomial for each of the two residue constituents at one common integer $n$. A difference in this field proves a difference over the rationals since all denominators divide products of $M!$ and $L$. Both residues in each comparison are multiples of $R$ and hence use the same set of offset shapes.

| $M$ | $L$ | Residues compared | Common $n$ | Normalized shapes | Polynomial values modulo $1,000,000,007$ |
|---:|---:|---|---:|---:|---|
| 8 | 840 | 0 and 420 | 7,560 | 552,960 | 368,052,610 and 574,637,144 |
| 9 | 2,520 | 0 and 840 | 25,200 | 39,813,120 | 846,742,750 and 606,328,593 |
| 10 | 2,520 | 0 and 1,260 | 27,720 | 39,813,120 | 477,520,397 and 744,579,518 |

Use Python 3 for `python3 periods.py`. With a C++20 compiler run the higher-parameter checks as follows:

```sh
c++ -O3 -std=c++20 period_probe.cpp -o probe
./probe 8 2
./probe 9 3
./probe 10 2
```
