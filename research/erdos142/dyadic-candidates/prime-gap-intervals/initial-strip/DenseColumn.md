# Rigidity of the dense branch at the one-logarithm scale

Work in $[0,N)$ with $N=p(k-1)+s$, $0\le s\le p$, $k=p+g$, and $p$ the largest prime at most $k$. Write $h=|A|$ for a hitting set of all $k$-term integer progressions and $t=h-(p-1)\ge0$. Let $C$ be one entire residue class modulo $p$ in this interval, of size $l\in\{k-1,k\}$. There are absolute positive constants $c,\delta$ such that if
$$
 |C\setminus A|\le\delta p,\qquad t+(g+1)^2\le c\frac{p}{(g+1)\log p},
$$
then $C\subset A$ at prime length. At composite length every site of $C$ except possibly its two endpoints belongs to $A$. All assertions hold for sufficiently large $p$; the estimates below are uniform under the stated hypothesis. The result applies in particular at every fixed gap $g$ for $h\le p+c_g p/\log p$.

In conjunction with [the one-logarithm projection dichotomy](ProjectionDichotomy.md) it follows that, at prime length, every hitting set below this size has a whole column or has every column smaller than $\varepsilon p$, for arbitrarily small prescribed $\varepsilon$ on reducing $c_\varepsilon$. The analogous alternative at a fixed composite gap has a complete column interior. The possibility of entirely thin columns is open.

## Counting a defect in a physical residue class

Write $H=\{0\le j<l:c_0+pj\in C\setminus A\}$, with $0\le c_0<p$, and put $m=|H|$, $B=|A\setminus C|=h-l+m$. Choose $d$ uniformly among the integers in $[p/100,p/90]$. There are at least $p/1000$ choices eventually. In the physical residue $r$ modulo $d$ the sites are $r+dv$ for $0\le v<n_r$. Append virtual selected coordinates $-1,n_r$. The gaps between consecutive selected or virtual coordinates in this list are at most $k$, by the step-$d$ progression condition.

The $C$-sites in this list have coordinates $b,b+p,\ldots,b+(M-1)p$. Indeed $p$ is coprime to $d$. Each $M\le103$ since $l=p+g+O(1)$ and $g=o(p)$. The first margin $b$ is between 0 and $p-1$. As $r$ varies, the first physical site of its column fibre runs over $c_0+jp$ with $0\le j<d$, giving
$$
 b=\left\lfloor\frac{c_0+jp}{d}\right\rfloor .
$$
By reflecting the whole integer interval, the last margin $n_r-1-(b+(M-1)p)$ obeys the identical counting bound with a possibly different $c_0$.

Suppose first the physical residue retains at least one $C$-site. Split its missing sites into runs, before, between, and after retained $C$-sites. Off-column hits in the corresponding open gaps are counted disjointly.

* Between two retained $C$-sites with $v$ missing sites the coordinate distance is $(v+1)p$. There are at least $v$ outside hits between them: $v-1$ hits would allow only $v$ jumps of at most $p+g$, which is too short since $vg<p$. If $v=1$ and exactly one outside hit $y$ is used, the two jumps straddling the missing site $x$ are both at most $p+g$ and sum to $2p$. In physical coordinates this forces $y=x+e d$ for some $0<|e|\le g$. For $g=0$ the configuration is impossible.
* If $v$ sites are missing before the first retained site, the distance from the virtual coordinate $-1$ is $b+vp+1$. At least $v-1$ outside hits are needed because $(v-1)(p+g)<vp$ for $v\ge1$. With exactly $v-1$ hits we must have $b+1\le vg\le103g$. Such a saving of one can occur in only $O(g+1)$ physical residues: the displayed formula for $b$ implies $j\le (103g+1)d/p$. The same holds at the right end by reflection.
* In a residue which loses its whole $C$-fibre, there are still $\lfloor n_r/k\rfloor\ge M-2$ hits, since $n_r\ge (M-1)p+1\ge(M-2)k$. Thus the saving relative to $M$ is at most two in each such residue.

Let $E_d$ count the residues losing the whole $C$-fibre. Define $H_0=H\cap[p/20,19p/20]$, the middle missing rows. Call $j\in H_0$ isolated at stride $d$ if no other element of $H$ is congruent to $j$ modulo $d$. Both $j-d$ and $j+d$ then lie in the column and are retained. Let $I_d$ count such $j$. Let $S_d$ count the isolated middles for which an outside hit $y=c_0+pj+ed$ exists with $0<|e|\le g$. The preceding counts give
$$
 B\ge m+I_d-S_d-2E_d-O(g+1). \tag{1}
$$

Each whole missing fibre contains at least 79 middle rows, so $E_d\le |H_0|/79$. For any fixed $j\in H_0$ and any other missing $j'$, at most 103 choices of $d$ can divide $j-j'$: the positive quotient $|j-j'|/d$ is at most 103. Consequently the probability that $j$ is not isolated is at most $103000m/p$. Choose e.g. $\delta=10^{-6}$. This gives $\mathbb E I_d\ge 0.89|H_0|$.

For each outside hit $y$, only $O(g+1)$ sites $x$ in the $p$-spaced column are within distance $gp/90$, and for each such distinct pair at most $g$ strides solve $|y-x|=|e|d$, $1\le|e|\le g$. Hence $\mathbb E S_d=O(g(g+1)B/p)=O(g(g+1))$, as $h\le2p$. Average (1), use $B-m=h-l\le t$, and absorb $2E_d$. We have proved the central estimate
$$
 |H_0|\ll t+(g+1)^2 . \tag{2}
$$

## Where the prime-stride tests can be hit

Refer to the physical rows $[pj,p(j+1))$, intersected with $[0,N)$. For any consecutive band of $L$ such rows let $I$ be its physical interval. Its complement has at most two intervals, furnishing at least $(N-|I|)/k-2$ disjoint ordinary $k$-progressions. Also $|I|\le Lp$ and $N/k\ge p-1$. Thus $|A\cap I|\le L+t+2$. The band contains at least $L-1$ sites of $C$ (only the final partial row can lack one). Subtract the retained column sites. There are at most
$$
 |A\cap(I\setminus C)|\le |H\cap\{\text{rows of }I\}|+t+3 \tag{3}
$$
outside hits in any such band. This also handles truncated end rows at composite length.

Put $a=\max(1,g)$. If there is a missing bottom site in a row $j<p/20$, take the **largest** such $j$. For $g\ge1$ consider this case only if some bottom interior site is missing, so that $j\ge1$. Write $x=c_0+pj$. For every prime $p/(4a)\le\ell\le p/(3a)$ consider the progression with $g$ steps backwards from $x$ and $p-1$ steps forwards. For $g=0$ this simply starts at $x$. Its left end is at least $x-p/3\ge0$ when $g>0$. Its right end is less than $N$ since $j<p/20$. All tested progressions lie in the same band of rows, starting no lower than $j-1$ and ending below $19p/20$. It contains at most two missing bottom rows because $j$ was the last, at most $|H_0|$ missing middle rows, and no missing top rows. Equations (2) and (3) bound all the available outside hits for these tests by $O(t+(g+1)^2)$. If instead a top interior site (or at prime length any top site) is missing, use the reverse direction: choose the **smallest** missing row above $19p/20$. At composite length it has a further column site on its right, so $g$ forward steps fit. The $p-1$ backward steps do not reach the bottom strip. The same bound follows.

If neither end strip has a missing interior site, then all missing sites other than at most the two endpoints are in $H_0$. Now $B=h-l+m=O(t+(g+1)^2)$. For any remaining middle hole take $g$ steps towards the shorter physical side and $p-1$ towards the longer. The former has room $p/3$ and the latter at least $(N-1)/2>(p-1)p/3$. At prime length, a missing endpoint has already been covered by one of the end-strip tests.

In either orientation the index of $x$ is $g$ or $p-1$. It is the unique index of its residue modulo $p$ in $[0,k)$, as $g<p$. Every tested progression therefore meets $C$ only at the missing site $x$. The prime number theorem supplies $\gg p/(a\log p)$ test strides uniformly. An outside hit $y$ can serve at most two: each participating prime divides $0<|y-x|<N<2p^2$ and $(p/(4a))^3>2p^2$ for all sufficiently large $p$ under the size assumption on $(g+1)^2$. Equations (2) and (3) contradict this many required hits if the absolute $c$ is sufficiently small. This proves the theorem.

At fixed $g\ge1$ and size $h\le k+s-3$, a complete column interior implies $h\ge k+s-3$: the mandatory and nonmandatory possibilities both start with $k+s-1$ sites before subtracting the at most two missing endpoints. At equality both endpoints are absent. A nonmandatory main column then has outward endpoint margins summing to $p+s-1$. Choose its endpoint with margin at least $p/2$ and use instead the primes in $[p/(8g),p/(6g)]$, with $g$ steps outwards. The same multiplicity count is incompatible with the $s$ available outside sites for $s\le c_g p/\log p$. This recovers the mandatory principal column, one hit in every other mandatory column, and the existing equality classification whenever the dense branch occurs.
