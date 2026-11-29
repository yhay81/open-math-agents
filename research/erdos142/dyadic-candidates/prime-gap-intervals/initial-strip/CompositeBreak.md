# An upper bound for the first break of the composite plateau

Let $k=p+g$, where $p$ is the largest prime at most $k$ and $g\ge2$. Put $N=p(k-1)+s$, $1\le s\le p$, and $D=\lfloor(p+s)/g\rfloor$. If $s\ge6D+3$, then
$$
 f(N,k)\le k+s-4 .
$$
For every fixed $\varepsilon>0$ there is $C_\varepsilon$ such that the same conclusion holds when $D\ge p^{1/2+\varepsilon}$ and $s\ge C_\varepsilon D/\log(2D)$, for sufficiently large $p$. The first conclusion uses no prime-distribution estimate. The second uses [the divisor-covering lemma](DivisorPairs.md) and a finite residue matching.

Choose the mandatory column $c=\lfloor(s-1)/2\rfloor$ and select its sites except three: $x_1=c$, $x_2=c+p$, $x_3=c+(k-1)p$. We may assume $k\ge5$. Selecting one site in each of the remaining $s-1$ mandatory columns costs $k+s-4$ sites altogether. Every progression of step $p$ is then hit. There is no larger allowed step.

If a progression of step $d<p$ avoids the selected sites in the main column, it must meet at least one of its three omissions, since its first $p$ terms visit every residue. The two left omissions have left room at most $p+c$, while the right omission has right room $s-1-c$. All three outer margins are less than $p+s$. If $d>D$, the number of steps of the progression on that outer side is less than $g$. The term $p$ indices toward the other side exists and lies in the same column. For this second site to be absent as well, the difference in row indices between two omissions must equal $d$; the only possibilities are $1,k-2,k-1$. The first is at most $D$ (Bertrand gives $g<p$), and the other two exceed $p-1$ since $g\ge2$. Thus only $d\le D$ require any repair.

There are $\lfloor(s-1)/2\rfloor$ disjoint pairs of other mandatory residues $c\pm r$ with $1\le r\le\lfloor(s-1)/2\rfloor$. For any one of the three omissions $x$ and any $d\le D<p$, assign one previously unused pair. Some $1\le a\le(p-1)/2$ has $ad\equiv\pm r\pmod p$, since the nonzero residues up to sign are exhausted. Choose $x\pm ad$ as the two auxiliary sites. When one lies outside $[0,N)$ choose any site of its prescribed column instead. In every $k$-term progression of step $d$ through $x$, the longer side has at least $(p-1)/2$ steps, so the chosen hitting site on that side is always inside. The elementary bound follows; unassigned mandatory columns may use any sites. The case $D\ge p$ cannot meet $s\ge6D+3$; in the logarithmic construction below one may cap $D$ at $p-1$.

For the sharper range, the divisor-covering lemma with parameter $D+1$ (the construction there uses only that the largest allowed step is less than the integer parameter, not its primality) yields $O_\delta(D/\log D)$ positive seeds $v$ with $d\mid v$, $v/d\le(2D)^{3\delta}$ for every required step. The only primes dividing a seed divide its core $b\le d<p$ or are small, so $v\not\equiv0\pmod p$. Distinct seeds have multiplicity at most $\mu=1+O(D^{1+3\delta}/p)$ modulo $p$. Make three copies, one per omission. With $H=\lfloor (p-1)/(2(2D)^{3\delta})\rfloor$, a seed $v$ is adjacent to a sign pair $r$ if $hv\equiv\pm r\pmod p$ for some $1\le h\le H$. The assignments $x\pm hv$ repair all steps covered by that seed.

Every nonzero $v$ has degree $\gg Hs/p$ when $Hs/p\to\infty$. Partition $[0,p)$ into $O(p/s)$ intervals of length at most $\lfloor(s-1)/2\rfloor$. Among the $H+1$ distinct residues $iv$, $0\le i\le H$, there are $\gg H^2 s/p$ pairs in the same interval. Each difference of indices occurs at most $H+1$ times and any given sign residue has at most two corresponding positive differences, which proves the bound.

For Hall's condition the small subsets of the seeds follow from this minimum degree. An offending larger subset would give at least $\gg Hs/(p\mu)$ distinct seed residues $S$, and at least $s/4$ unused positive target residues $Y$, after $C_\varepsilon$ is chosen large. There would be no triples $(v,h,y)\in S\times[1,H]\times Y$ with $vh=y$ modulo $p$. Multiplicative character orthogonality, Pólya–Vinogradov on the interval $[1,H]$, and Parseval give a main term $H|S||Y|/(p-1)$ with error $O(\sqrt{p|S||Y|}\log p)$. The main term is greater if
$$
 |S||Y|\gg p^3(\log p)^2/H^2 .
$$
Indeed $\mu\ll D^{3\delta}$ as $D\le p$, so the product is $\gg D^{2-6\delta}/(\log p)^2$, while the right side is $O(pD^{6\delta}(\log p)^2)$. For $D\ge p^{1/2+\varepsilon}$ this holds with $\delta$ any sufficiently small positive constant in terms of $\varepsilon$. Thus the assignments exist. This yields a break at $s\ll_\varepsilon (p/g)/\log(2p/g)$ for gaps $2\le g\le p^{1/2-\varepsilon}$ and at $s\ll p/g$ for unbounded gaps in general. A single missing interior site of a given main column requires $\gg p/(g\log p)$ outside sites from the prime-step tests in the exact plateau proof.

## The logarithmic saving for all actual prime gaps

There is an absolute $C$ such that, for every sufficiently large $k$ with $g=k-p\ge2$, the first break occurs at a remainder
$$
 s\le C\frac{p}{g\log p}.
$$
Indeed the same construction works whenever $s\ge C D/\log(2D)$. By the prime-gap estimate of Baker, Harman and Pintz one has $g=O(p^{0.525})$, so $D\ge p^{0.47}$ for sufficiently large $p$, and $\log(2D)\asymp\log p$. Choose the smallest integer $s$ above a sufficiently large constant times $p/(g\log p)$; then $D\le2p/g$ and this choice satisfies the construction hypothesis. [Baker, Harman and Pintz, Theorem 1](https://doi.org/10.1112/plms/83.3.532)

Fix $\delta=10^{-4}$. Above $D\ge p^{0.51}$ the character argument already works with this value, since $0.51(2-12\delta)>1$. It remains to handle $p^{0.47}\le D\le p^{0.51}$. Every distinct seed has an integer representative in $[1,V]$ with $V\ll D^{1+3\delta}<p^{0.52}$. Thus in the putative Hall obstruction above, after removing the at most threefold duplication from the three missing sites, the distinct seed set has $|S|\gg D^{1-3\delta}/\log p$. The unused positive target set has $|Y|\gg D/\log p$.

For nonzero $a\bmod p$, Hölder's inequality in the target and additive orthogonality give
$$
 \left|\sum_{v\in S}\sum_{y\in Y} e_p(ay/v)\right|^4
 \le |Y|^3 p\,E_+([1,V]^{-1}).
$$
Bourgain and Garaev's Theorem 1 with $k=2$ gives $E_+([1,V]^{-1})\le (V^{8/3}+V^4/p)V^{o(1)}\le V^{8/3+o(1)}$ throughout this range. The fourth power of the relative bound, after division by $(|S||Y|)^4$, is therefore
$$
 \ll pD^{-7/3+20\delta+o(1)}\le p^{-0.08}.
$$
The count of pairs with $y/v\in[1,H]$ is the finite additive Fourier expansion of the interval indicator. Its constant term is $(H/p)|S||Y|$. The sum of the absolute normalized Fourier coefficients of an interval is $O(\log p)$, by the finite geometric series. Thus the whole nonconstant error is $O(p^{-0.02}\log p)|S||Y|$, smaller than the main term since $H/p\asymp D^{-3\delta}$. This excludes the Hall obstruction for the remaining range and proves the uniform claim. [Bourgain and Garaev, Sumsets of reciprocals in prime fields and multilinear Kloosterman sums, Theorem 1](https://doi.org/10.1070/IM2014v078n04ABEH002703)
