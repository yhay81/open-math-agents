# A polylogarithmic exact plateau at the prime square

For every sufficiently large prime $p$ and $0\le s\le c p/(\log p)^{14}$, with an absolute $c>0$,
$$
 f(p(p-1)+s,p)=p+s-1.
$$
At equality the hole set consists of one complete column modulo $p$ and one site in each remaining mandatory column. There are $p$ minimizers if $s=0$, and $s p^{s-1}+(p-s)p^s$ if $s\ge1$. We give an elementary transfer between consecutive dyadic moduli that turns the local affine rigidity of singleton runs into a global column. [Korsky, Lemmas 2.1–2.2](https://arxiv.org/html/2606.01780v2#S2)

Use the interval $[0,N)$, $N=p(p-1)+s$, and write $A$ for a progression-hitting set with $h\le p+s-1$ sites. Set $\lambda=h-p+2\ge1$ and $w=\log p$. We first retain absolute implicit constants in all error estimates. Let $R=\lceil C_0 w^{12}\rceil+2$, with $C_0$ from Korsky's local lemma. Let $K\ge1$ be a fixed large absolute constant, $T$ the largest power of two below $p/(KRw)$, $J=\log_2 T$, and $R_0=\lceil16p/T\rceil$. For large $p$ one has $R<R_0$, and $J=O(w)$. Our estimates will yield an off-column bound $O(Kw^{13}\lambda+p/(Kw)+p/w^{10})$, with implied constant absolute and independent of $K$.

## Labels across consecutive moduli

In each residue class modulo $d$, partition the increasing list of sites into successive complete blocks of $p$ sites and a terminal segment. Every complete block contains a point of $A$. There are more than $N/p-d\ge p-1-d$ complete blocks altogether. After reserving one point in each complete block, at most $\lambda+d$ points remain. There are therefore $O(\lambda+d)$ runs of singleton complete blocks across the residues, and $O(H(\lambda+d))$ selected sites outside the runs with at least $H$ blocks. Korsky's local lemma applies to each such run whenever $H\ge R$. Its integer slope in the coordinate of the residue is an odd integer $e$ in $[p-2p/H,p]$. The physical points of that run lie in one class $b\bmod e$. Attach to each of them the label $(e,b)$, taking $0\le b<e$. All unlabelled sites at the given modulus have an undefined label. For $d=1$ use cutoff $H=R_0$; for the other dyadic moduli use $R$.

Compare modulus $d$ to $2d$. The parent run intervals, repeated in both child residues, and the child run intervals intersect in $O(\lambda+d)$ intervals, with total physical length at most $2dN$. If their coordinate slopes $e$ and $f$ differ, common sites are separated by
$$
 d\operatorname{lcm}(e,2f)=2def/\gcd(e,f)\ge dpR/4,
$$
as $e$ is odd and $\gcd(e,f)\le|e-f|\le2p/R$. If the slopes coincide at a common site, so do the residue labels. Consequently, including all undefined labels, the number of sites on which the comparison fails is $O(R\lambda+Rd+p/R)$, except that the first comparison also costs $O(R_0\lambda)$. The contribution to the mismatch count from different slopes alone is bounded by the number of intersection intervals plus their total length divided by $dpR/4$.

For $d_j=2^j$, $1\le j\le J$, let $B_j$ count the sites whose original label or $d_j$-label is undefined, or for which these labels disagree. With $B_0$ the number of initial undefined sites, summing adjacent comparisons gives
$$
 B_j\ll R_0\lambda+j(R\lambda+p/R)+R d_j,\qquad B_0\ll R_0\lambda.
$$
This estimate accumulates errors additively.

At each level $j$ form a family of integer sets $W^j=(W^j_L)_L$, indexed by every possible label $L=(e,b)$. The member $W^j_L$ consists of $(x-b)/e$ over sites carrying this label at modulus $d_j$; undefined sites are omitted. Write $W=W^0$ and equip these families with the translation-invariant metric
$$
 D(X,Y)=\sum_L|X_L\mathbin\triangle Y_L|.
$$
The adjacent comparison gives $D(W^j,W^{j+1})\le2\delta_j$, where $\delta_j$ is its failed-site count. A success contributes exactly the same label and coordinate to both families. At level $j$ the site's successor on the same run moves its own coordinate by $d_j$. Only run ends can fail to have a successor in $W^j_L$. Thus $D(W^j,W^j+d_j)\le 2\cdot\#\{\text{long runs at level }j\}=O(\lambda+d_j)$.

To realize any shift $t\le T$, move through the levels $j=0,\ldots,J$ in order. At each one apply its translation by $d_j$ if the corresponding binary digit of $t$ is $1$. Between levels replace the family by the next, already translated by the accumulated shift. At the final translation $t$ return through the unshifted list of levels with common displacement $t$. The triangle inequality and translation invariance yield
$$
 D(W,W+t)\le2\sum_{j<J}D(W^j,W^{j+1})
       +\sum_{j\le J}D(W^j,W^j+d_j)
       \ll E_*:=R_0\lambda+J(R\lambda+p/R)+R T .
$$
In particular $E_*\ll K w^{13}\lambda +p/(Kw)+p/w^{10}$ for sufficiently large $p$. This follows every adjacent label comparison at most twice, regardless of the binary expansion. Below write $E$ for a fixed absolute constant times $E_*$ bounding all these translations.

## Eliminating all other slopes

For each finite $W\subset\mathbb Z$, the average of $|W\cap(W+t)|$ over $1\le t\le T$ is at most $|W|^2/T$. Thus all labels with $|W_L|\le T/2$ have total mass at most $2E$. If $e<p$, every class modulo $e$ contains a $p$-term progression, since $N\ge p(p-1)\ge pe$. Its assigned class contains at most
$$
 h-e+1\le\lambda+2p/R_0<T/2
$$
sites, using $\lambda=o(T)$ under the hypothesis. It follows that outside at most $2E+B_0$ sites, all points have original slope $p$. For the remaining labels write $c$ for their residues modulo $p$ and $W_c$ for their row coordinates $(x-c)/p$.

## Matching the surviving columns

Choose a fixed constant $C=2^{20}$, and let $d_0$ be the largest power of two at most $T^2/(Cp)$. Set $x=(p-1)/d_0$, $H=T/(32d_0)$, $u=\lfloor x/H\rfloor$, $m=\lfloor x/u\rfloor$ and $d=m d_0$. All are positive for sufficiently large $p$, and the floor operations give
$$
 d\sim T/32,\qquad m=O(p/T),\qquad 0\le (p-1)-ud<d_0 u<d/8 .
$$
Indeed $x/H\sim32p/T\to\infty$, $m\sim H$, and $u/H\le1024p d_0/T^2\le 1024/C$. In particular $d_0\le T$ and is one of the dyadic moduli already analyzed. The number of nonsingleton complete blocks over all residues modulo $d$ is at most
$$
 h-d\lfloor(p-1)/d\rfloor=\lambda-1+((p-1)\bmod d)<d/2,
$$
because the initial $pd\lfloor(p-1)/d\rfloor$ sites furnish that many complete blocks and $\lambda=o(d)$.

Call an original slope-$p$ site matched if its slope is also $p$ in a long $d$-coordinate run. To bound the number $U$ of unmatched original slope-$p$ sites, neglect the $B_{\log_2d_0}$ original discrepancies and compare $d_0$-coordinate runs of slope $p$ to $d$-coordinate runs of any slope $f\ne p$. The parent intervals replicated over their $m$ children and the new intervals yield $O(m(\lambda+d_0)+\lambda+d)=O(m\lambda+d)$ intersections, of total physical length at most $dN$. Since $p\nmid m$ and $1\le f<p$, the spacing of common sites is $d_0\operatorname{lcm}(p,mf)=dpf$. It is at least $dp^2/2$ and their total number is $O(m\lambda+d+1)$. The new short runs cost $O(R(\lambda+d))$. Combining these bounds,
$$
 U\ll B_{\log_2 d_0}+m\lambda+d+R(\lambda+d)+1
   \ll E_*:=R_0\lambda+J(R\lambda+p/R)+RT .
$$
Here $m=O(p/T)=O(R_0)$, and one may always replace $E$ by a fixed absolute multiple of $E_*$.

For each $c$ let $M_c\subset W_c$ consist of its matched row coordinates. Discard columns for which these row coordinates occupy at most $3d/4$ classes modulo $d$. For any $z$ in a discarded $W_c$, at least $T(1/4-d/T)\ge T/8$ shifts in $1\le t\le T$ have $z+t$ outside the matched residue classes. For fixed $t$, summing over $c$ the number of $z\in W_c$ with $z+t\notin M_c$ costs at most $E+U$, by the translation bound and injectivity in each column. Averaging shows that discarded columns have total mass $O(E+U)$. The row map $z\mapsto c+pz$ bijects residues modulo $d$, so every retained column also has matched sites in more than $3d/4$ *physical* residue classes.

Two retained columns would share more than $d/2$ physical classes with matched representatives. There are fewer than $d/2$ nonsingleton complete blocks across all $d$ classes. In some common class all complete blocks are singleton. Both representatives then belong to the same run, whose coordinate slope is $p$. They have the same residue modulo $p$. Therefore at most one column is retained, and all but $O(E_*)$ of $A$ lie in that one column. Such a column exists since $h\ge p-1$ and the estimates below are $o(p)$.

## Recovering the column

Choose $K$ sufficiently large and then $c$ sufficiently small. Since $\lambda\le s+1$, the absolute bounds above make $|A\setminus C|<p/(50\log p)$ for all sufficiently large $p$. If a site $x$ of this column were missing, each prime $p/4\le\ell\le p/3$ supplies a $p$-term progression with endpoint $x$ on the longer side of the ambient interval. Its sole site in $C$ is $x$. Each of its possible hits $y\notin C$ accounts for at most two primes, since they divide $0<|y-x|\le p^2$ and three such primes have product exceeding $p^2$. The prime number theorem gives at least $p/(20\log p)$ choices for large $p$, a contradiction. Hence the column is complete.

There are $s$ columns of length $p$, each requiring a hit for its own progression of step $p$. Every other progression in this range has step below $p$ and visits every residue. Counting the complete column and one point in each other mandatory column gives $p+s-1$, and each choice attains it. The complete column is unique because $s=o(p)$. This yields the enumeration in the theorem.

## Composite progression lengths

Let $p$ be the largest prime at most $k=p+g$, $g\ge1$, and let $N=p(k-1)+s$, $1\le s\le p$. Put $w=\log p$. There is an absolute $c_1>0$ such that the following two conditions imply $f(N,k)=k+s-3$ for sufficiently large $p$:
$$
 g^2(g+s+2)(w^{14}+g w^4)\le c_1 p,
 \qquad g(w^{13}+g w^3)\le c_1\sqrt p .
$$
In particular every fixed prime gap $g$ admits the exact plateau up to $c_g p/(\log p)^{14}$. At equality all interior sites of a unique mandatory column are selected, its endpoints are absent, and each other mandatory column contributes one site. When $1\le s\le g$ there are exactly $s k^{s-1}$ minimizers.

Here are the changes in the proof. Use $h\le k+s-3$, $\lambda=h-p+2\le g+s$, a large absolute parameter $K$, and
$$
 R=\lceil C_0(\log k)^{12}+K g w^2\rceil+2,\quad
 T=2^{\lfloor\log_2(p/(KgRw))\rfloor},\quad
 R_0=\lceil32k/T\rceil .
$$
The assumptions give $p\sim k$. By choosing $c_1$ sufficiently small after $K$, we can ensure $T\ge 2^{14}\sqrt{k}$, $\lambda<T/16$, the existence of the dyadic $d_0$ used above, and $u,m\to\infty$. The partition now uses blocks of $k$ terms. Since $N\ge k(p-1)$ and $N\le pk$, all exceptional-block counts, run comparisons, and row-coordinate translation bounds remain valid with slope range $[k-2k/R,k]$ and the same absolute constants up to a fixed factor. The levelwise symmetric-difference argument is unchanged. The total error is bounded by
$$
 E_*\ll K g R w\lambda+k w/R+RT
       \ll K g R w\lambda+p/(Kgw).
$$
All subsequent matching errors are also $O(E_*)$. The two numeric hypotheses ensure this quantity is smaller than any prescribed small constant times $p/(gw)$: first choose $K$ large and then $c_1$ small, using $R\ll w^{12}+Kgw^2$.

For $e<p$, the original capacity estimate is $h-e+1\le\lambda+2k/R_0<T/2$. For $p<e\le k$, a prime divisor $q$ of $e$ is at most $\sqrt k$ and exceeds $R_0$ by the complete-residue property of the original singleton run. In every residue modulo $q$, the initial $kq\lfloor(p-1)/q\rfloor$ sites force at least $\lfloor(p-1)/q\rfloor$ distinct hits. Any one $q$-class therefore contains at most
$$
 h-(q-1)\lfloor(p-1)/q\rfloor\le\lambda+p/q+q<T/2
$$
selected sites. All labels of slope different from $p$ are consequently removed by the small-set argument. In the final comparison of coordinate slopes $p$ and $f\ne p$, one still has $\gcd(p,f)=1$, since $1\le f\le k<2p$. The physical spacing bound $dpf$ and the residue overlap argument transfer verbatim. We obtain a single column with fewer than $p/(50g\log p)$ selected sites outside it.

For a missing interior site $x$, its shorter and longer sides accommodate respectively $g$ and $p-1$ steps of any prime difference $p/(4g)\le\ell\le p/(3g)$. The indices $g$ and $p-1$ are unique modulo $p$ among $0,\ldots,k-1$. Each such progression forces an off-column hit divisible in difference from $x$ by $\ell$. The second numeric assumption gives $g\ll p^{1/4}$, so $(p/(4g))^3>2p^2\ge N$ for large $p$. At most two of the primes can use each outside site, whereas the prime number theorem supplies at least $p/(20g\log p)$ of them uniformly. Thus the whole column interior is required. The same argument applies at one boundary endpoint if the principal column is nonmandatory. The lower bound, the matching upper construction by extending the case $s=1$, and the final enumeration now follow exactly as in the last section of [LongPlateau.md](LongPlateau.md).
