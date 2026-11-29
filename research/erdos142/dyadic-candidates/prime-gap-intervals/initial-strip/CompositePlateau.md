# An exact plateau for composite progression length

Let $p<k$ be the largest prime at most $k$, put $g=k-p\ge1$, and let $N=p(k-1)+s$ with $1\le s\le p$. For all sufficiently large $k$, assuming
$$
 g(g+s)\le \frac1{10000}\frac{\sqrt{k}}{\log k},
$$
the minimum hitting-set size and the ordinary extremal size are
$$
 f(N,k)=k+s-3,\qquad r_k(N)=p(k-1)-k+3.
$$
The argument uses affine rigidity of coordinate runs in full $k$-blocks, including the complete-residue property in consecutive singleton blocks. [Korsky, Lemmas 2.1–2.2](https://arxiv.org/html/2606.01780v2#S2)

## The upper construction for every remainder

Use $[1,N_1]$ with $N_1=p(k-1)+1$. Place the $k-2$ holes $1+ip$ for $1\le i\le k-2$. Each possible positive difference is at most $p$. The sole progression with difference $p$ begins at 1 and meets the holes. For a difference $d<p$ the first $p$ terms contain one residue equal to $1\pmod p$. If the residue hit is at 1, the progression starts there and also contains $1+pd$ because $k\ge p+1$. As $1\le d\le p-1\le k-2$, this is an interior hole. The endpoint $N_1$ is handled by reflection. This gives an upper bound of $k-2$. Append all $s-1$ new sites as holes, obtaining $f(N,k)\le k+s-3$ for every $1\le s\le p$. No factorization condition on the gap is needed for this direction.

## Concentration of a small hitting set

Switch to $[0,N)$. Suppose a hitting set $A$ of size $h\le k+s-4$ exists and put $\lambda=h-p+2$. Ordinary full $k$-blocks give $h\ge p-1$, so $1\le\lambda\le g+s$. At most $2\lambda$ selected points are outside singleton full blocks and there are at most $\lambda$ ordinary singleton runs. Within a sufficiently long ordinary run, the step is an integer $1\le e\le k$ and the offsets in consecutive blocks decrease by $k-e$. The exceptional short runs have length $O((\log k)^{12})$.

If $e<p$, every residue modulo $e$ has a $k$-term progression because $ke\le k(p-1)\le N$. A run of this slope has length at most
$$
 \min\{h-e+1,1+(k-1)/(k-e)\}\le \lambda+\sqrt{k}+1.
$$
If $p<e\le k$, a prime divisor of $e$ is at most $\sqrt{k}$. Any set of that many consecutive singleton blocks would have to realize a complete residue system modulo this divisor, impossible on the given slope. Thus each such run has at most $\sqrt k$ points. This includes the possibility $e=k$.

Set $u=\lfloor\sqrt p/2\rfloor$, $d=\lfloor(p-1)/u\rfloor$ and $v=p-1-ud<u$. We have $N\ge k(p-1)\ge udk$, so each residue modulo $d$ has at least $u$ full coordinate $k$-blocks. Since $h-ud=\lambda-1+v<d$, there is a residue $r$ in which every full coordinate block is a singleton. This entire run has at least $u$ blocks and hence is affine in the coordinate $z$ defined by $x=r+dz$. We use $p\sim k$, which already follows from $g\le k^{1/4}$ under the stated hypothesis.

An ordinary slope-$p$ run of length at least $8d+1$ contains the interval from its first to its last selected point. Within that interval all sites from its column modulo $p$ belong to the run and all other sites are absent from $A$. Its diameter is at least $8dp$. The coordinate interval in residue $r$ therefore includes at least $8p\ge4k$ consecutive integers for large $k$. Removing its partial end blocks leaves at least two successive full coordinate $k$-blocks. Their singleton hits are consecutive among the column sites in this residue, which have coordinate spacing $p$ because $p\nmid d$. Thus the common coordinate slope of the global run in $r$ is exactly $p$. Every ordinary slope-$p$ run of length at least $8d+1$ agrees with this same column $C$ modulo $p$.

The points outside such long ordinary runs number at most $27\lambda\sqrt{k}$ for all sufficiently large $k$. This uses $d\le3\sqrt k$, the run bounds above, $\lambda\le\sqrt k$, and the $2\lambda$ exceptional points. Since $h\ge p-1$ and $\lambda\le\sqrt k/(10000g\log k)$, there is at least one such long run. In particular $|A\setminus C|\le27\lambda\sqrt k$.

## Only the endpoints of the column can be absent

Suppose an internal site $x$ of $C\cap[0,N)$ is absent. Both sides of $x$ have room for at least $p$ integer steps, and one has room for at least $(N-1)/2$. For each prime
$$
 \frac{p}{4g}\le\ell\le\frac{p}{3g}
$$
use a $k$-term progression of difference $\ell$ through $x$, placing $g$ steps on the shorter side and $p-1$ on the longer side. These lengths fit since $g\ell\le p/3$ and $(p-1)\ell\le p^2/3\le (N-1)/2$ for large $k$. The index of $x$ is $g$ or $p-1$, depending on the orientation. Both indices occur only once modulo $p$ among $0,\ldots,k-1$ because $g<p$. Consequently the progression contains no second site of $C$. Its hit $y\in A\setminus C$ satisfies $\ell\mid |y-x|$.

The prime number theorem gives at least $p/(20g\log p)$ such primes uniformly here, by applying it at the scale $p/g\to\infty$. Each $|y-x|\le N\le 2p^2$ has at most two distinct prime factors in that interval, since $g=O(k^{1/4})$ and $(p/(4g))^3>2p^2$ for large $k$. Thus $|A\setminus C|\ge p/(40g\log p)$, contradicting $27\lambda\sqrt k$ under the stated hypothesis. Therefore all but potentially the first and last sites of $C\cap[0,N)$ are selected.

The first $s$ residues modulo $p$ are mandatory and have $k$ sites each. The other columns have $k-1$ sites. If $C$ is mandatory, its $k-2$ interior sites together with the $s-1$ other required classes force $k+s-3$ selected sites. Otherwise its $k-3$ interior sites and all $s$ required classes give the same bound. This proves the plateau, including $g=1$.

## Counting all minima for the initial remainders

The concentration proof still applies when $h=k+s-3$, as $\lambda\le g+s$. The column with all its interior sites is unique: two interiors would already contain at least $2(k-3)>h$ points. Both its endpoints must be absent, since the interior sites and the other required columns already use the full budget.

A nonmandatory principal column is impossible. If its residue is $r\ge s$, the outside margins at its first and last sites are $r$ and $p+s-1-r$. Their sum is $p+s-1$, so at least one boundary margin is $\ge p/2$. The other side of that site extends almost the full interval. The preceding prime-step test through this endpoint therefore still fits: $g\ell\le p/3$ on the shorter side and $(p-1)\ell\le p^2/3$ on the longer side. It again forces $p/(40g\log p)$ off-column sites, whereas the exact budget permits only $s$. This contradicts the small-gap assumption.

For $1\le s\le g$, the number of minimum hitting sets is consequently
$$
 s k^{s-1}.
$$
For any mandatory principal residue $r<s$ choose its $k-2$ interior sites. Each endpoint has distance less than $g$ from the corresponding ambient boundary. If a progression of step $d<p$ contains the first endpoint, its index $i$ is less than $g$. The term at index $i+p\le k-1$ is another column site, lying strictly between the column endpoints since $d\le p-1<k-1$. The last endpoint is handled by reversal. Thus these interior sites hit every progression of step below $p$. Arbitrarily choose one of the $k$ sites in each of the other $s-1$ mandatory columns to hit step $p$. There are no larger steps because $s\le p<k$. Uniqueness of the principal column and the budget establish the displayed count.

### A closed count for the next remainders

For $g<s\le2g$, put $w=s-g$. The exact number under the same strip hypothesis is
$$
 s k^{s-1}
 -w(w+1)(k-2)^g(k-1)^{w-1}
 +w(w-1)(k-2)^{g+1}(k-1)^{w-2},
$$
with the final term taken to be zero when $w=1$. In particular $g=1,s=2$ gives exactly four minima.

For a mandatory principal residue $r$, the outward margins $r$ and $s-1-r$ are each less than $2g$. An ambient progression of step $d<p$ missing the column interior must hit precisely one endpoint. Its index measured from the nearer ambient boundary must be at least $g$, since otherwise the term $p$ indices farther inward is an interior hit. Hence $gd$ must fit in the corresponding outward margin, forcing $d=1$. At most one endpoint has margin at least $g$, because their sum is $s-1<2g$.

Suppose $r\ge g$. The windows still to hit are exactly $[a,a+k-1]$ for $0\le a\le r-g$. A single such window forbids two of the $k$ choices for an auxiliary column $u$ when $a\le u\le a+g-1$, and one choice in every other auxiliary column. The first forbidden choice lies in row 0 when $u\ge a$, the second in row 1 when $u\le a+g-1$. The excluded principal residue $r$ lies strictly above the overlap. Thus there are $U=(k-2)^g(k-1)^{w-1}$ configurations avoiding that window. For the union of two successive windows the overlap has $g+1$ residues, so there are $V=(k-2)^{g+1}(k-1)^{w-2}$ configurations avoiding both.

For any nonempty group of windows, their union is determined by the smallest and largest start, as their start span is below $k$. In inclusion–exclusion, if these extremes differ by at least two, the optional intermediate starts cancel. The number of good auxiliary choices is therefore $k^{s-1}-(r-g+1)U+(r-g)V$. The case $s-1-r\ge g$ is its reflection. The other principal residues permit every auxiliary choice. Summing yields the displayed formula.
