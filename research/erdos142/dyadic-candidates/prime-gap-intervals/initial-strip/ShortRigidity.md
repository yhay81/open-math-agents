# A shorter threshold for affine singleton runs

Let $n$ be the progression length and write $w=\log n$. There are absolute $C,n_0$ such that each run of at least
$$
 R=C\left(\frac{\log n}{\log\log n}\right)^5
$$
consecutive singleton $n$-blocks is affine in the coordinate of its residue class, for $n\ge n_0$. The constant threshold for sufficiently large $n$ uses the ineffective counting statement in Xylouris's thesis. The estimate concerns ordinary intervals and all coordinate subintervals whose contained positive-step $n$-progressions are hit.

Korsky's local hypotheses give increasing selected coordinates $x_i=n(j_0+i)+a_i$ for $0\le i<M$, with $0\le a_i<n$. In every $b$ consecutive blocks, the selected $x_i$ form a complete residue system modulo $b$. Consecutive selected coordinates differ by at most $n$. Korsky's finite-difference argument interpolates $x_i$ by the Newton polynomial $P(I)=\sum_{j=0}^{M-1} c_j\binom Ij$, where $c_j=\Delta^j x_0$. For $j\ge2$, $|c_j|\le2^j n$ and $c_j$ is divisible by every prime at most $j$. This argument only uses congruences inside the run. By the prime number theorem it follows that $D=\deg P\le5w$ for sufficiently large $n$. [Korsky, proof of Lemma 2.2](https://arxiv.org/html/2606.01780v2#S2)

Suppose $D\ge2$. For integer $m=\lfloor(M-1)/D\rfloor$ the forward difference at spacing $m$ gives
$$
 \Delta_m^D P(0)=c_D m^D=\Delta_m^D a_0,\qquad 1\le|c_D|m^D\le 2^D n.
$$
The linear part of the coordinates cancels and all sampled indices are available. Since $M\ge R$ and $D\le5w$, we have $m\ge w^3$ for large $n$. Hence $D\log(m/2)\le w$ and $D\le w/(2\log w)$. The number of distinct prime factors of $c_D$ is at most $7w$, by $|c_D|\le 2^D n$.

Xylouris proves that for every sufficiently large modulus $u$ and each reduced residue modulo $u$, there are at least $u^{3.21}$ distinct primes up to $u^5$ in that class. Apply this with $u=D\lceil w^{2/5}/D\rceil$, so $w^{2/5}\le u\le D+w^{2/5}\le w/\log w$ for large $n$. Among the primes equal to one modulo $u$ there is consequently one prime $q$ not dividing $c_D$, since $u^{3.21}>7w$. In particular $q\equiv1\pmod D$, $q>D$, and $q\le u^5\le R$. The applicability threshold in the cited theorem is absolute and ineffective. [Xylouris, 2011 doctoral dissertation, Theorem 2.2(a), printed page 12](https://d-nb.info/1017437416/34)

The reduction of $P$ in $\mathbb F_q[I]$ has degree $D$ because $q>D$ and $q\nmid c_D$. The run's complete residues imply it permutes $\mathbb F_q$. Raising to exponent $(q-1)/D$ and summing over all field elements produces zero from the permutation property, and the negative of its nonzero leading coefficient to this power from its degree $q-1$. This contradiction proves affinity. The physical slope assertions and complete-residue exclusions in Korsky's lemma then follow as before.

In [the dyadic transfer](DyadicColumn.md), $R\asymp(w/\log w)^5$ now suffices. For the prime plateau take $T\asymp p/(KRw)$ and $R_0\asymp KRw$ as before. The off-column bound is $O(KRw\lambda+p/(Kw)+p w/R)$. This gives the exact prime optimum and enumeration for
$$
 s\le c p\frac{(\log\log p)^5}{(\log p)^7}.
$$
The same exponent applies at any fixed composite gap $k-p$. The varying-base refinement of the dyadic transfer improves the numerator by a further factor of $\log\log p$ when used with the corresponding final matching argument.
