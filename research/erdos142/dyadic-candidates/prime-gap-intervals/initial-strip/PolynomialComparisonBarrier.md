# A sharp local cost for comparing polynomial labels

A single ordinary singleton run may have $\asymp\log n$ sites, all of whose exact curve labels change when the modulus doubles, even when every full block at both levels contains exactly one selected point. Thus no uniform $o(\log n)$ cost *per run* can replace the root count in [PolynomialColumn.md](PolynomialColumn.md) by extending polynomial labels to shorter runs. This is a local obstruction. It does not establish optimality of the accumulated error across the full ladder of moduli.

Take an even $M\ge6$ and $L=\operatorname{lcm}(1,\ldots,M)$. Suppose $n\ge4ML$, and let $e$ be the largest integer at most $n$ congruent to $1\pmod L$. On $[0,nM)$ select
$$
 x_i=n-1+e i-L\mathbf 1_{i=M-1},\qquad 0\le i<M.
$$
Since $0\le n-e<L$, the offsets $x_i-in$ belong to $[0,n)$ and are nonincreasing. For each $d\le M$, $x_i\equiv n-1+i\pmod d$, so every consecutive $d$ indices give all residues modulo $d$. The first and last $d$ blocks hit each residue and the gap between successive hits in one residue is at most $nd$. Thus every $n$-term progression is hit. This uses the singleton characterization from [the finite enumeration](../../candidate-prior/prime-gap-boundary/local-rigidity/SingletonEnumeration.md).

At modulus one the unique interpolating polynomial of degree below $M$ is $n-1+eX-L\binom X{M-1}$, of degree $M-1$. In either residue modulo two, there are $M/2$ full coordinate blocks. Each has just one point since the two ordinary blocks furnishing it contain one site of each parity. The polynomial interpolating this child's physical coordinates has degree at most $M/2-1$. Scaling and translating the argument preserve the degree, so all $M$ original curve labels differ from their child labels. For fixed $0<\varepsilon<1$ and even $M\sim(1-\varepsilon)\log n$, the prime number theorem ensures $n\ge4ML$, giving the claimed asymptotic scale.
