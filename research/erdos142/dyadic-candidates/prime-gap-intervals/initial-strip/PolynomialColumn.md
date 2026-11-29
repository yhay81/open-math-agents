# Tracking polynomial labels across dyadic scales

Write $f(N,k)=N-r_k(N)$ for the minimum number of sites hitting every increasing $k$-term progression in $[0,N)$. For all sufficiently large primes $p$ and $0\le s\le c p/(\log p)^3$,
$$
 f(p(p-1)+s,p)=p+s-1.
$$
Every optimum has one complete column modulo $p$ and one site in each other mandatory column. Thus the number of optima is $p$ if $s=0$, and $s p^{s-1}+(p-s)p^s$ if $s\ge1$. For each fixed $g\ge1$, if $p$ is the largest prime at most $k=p+g$, then $f(p(k-1)+s,k)=k+s-3$ throughout $1\le s\le c_g p/(\log p)^3$, with the same interior-column classification as [the fixed-gap argument](LongPlateau.md).

This proof tracks a curve of degree up to $O(\log k)$ at each site, using only the Newton interpolation part of Korsky's local lemma. The finite-field permutation argument supplying a long affine run is unnecessary here. We give a separate consequence for square intervals at the end. [Korsky, first part of Lemma 2.2](https://arxiv.org/html/2606.01780v2#S2)

## Local polynomials with a physical parameter

Let $w=\log k$ and $R=\lceil 10w\rceil+2$. For any modulus $d$ and residue $0\le r<d$, list the sites as $x=r+d u$. Partition the nonnegative coordinates $u$ into successive full $k$-blocks and one final shorter segment. In a run of $M\ge R$ singleton full blocks let $i=\lfloor u/k\rfloor$ be the absolute block index, and write the selected coordinate as $ki+a_i$, $0\le a_i<k$. Adjacent hits differ by at most $k$ in coordinate units, and the hits in any $b$ consecutive singleton blocks form a complete residue system modulo $b$. The latter follows by partitioning their union into $b$ progressions of $k$ sites.

On the consecutive indices of such a run there is a rational polynomial $P(i)$ equal to the *physical* selected site $r+d(ki+a_i)$. It has degree between $1$ and $5w$ for all sufficiently large $k$, and its coefficients have denominator dividing $\lfloor5w\rfloor!$. In fact, interpolate the coordinate $ki+a_i$ first in the Newton basis at the first index. Its $j$th coefficient for $j\ge2$ has absolute value at most $2^j k$ and is divisible by every prime at most $j$. For a prime $q\le j$, overlapping complete systems of size $q$ give $u_{i+q}\equiv u_i\pmod q$, whence every $q$th finite difference and thus every subsequent difference is divisible by $q$. The prime number theorem makes the product of primes through $j$ exceed $2^j k$ for $j\ge5w$ and sufficiently large $k$. Translate the origin of the Newton basis by its integer index and multiply by $d$ and add $r$ to recover $P$. The run contains distinct sites, so $P$ is nonconstant. For $d=1$ it is integer-valued at every integer.

Record the equivalence class $L$ of $F(X)=P(X/d)$ under all integer translations of its argument. Fix one representative $\Phi_L$ of each equivalence class. There is a *unique* integer $n$ such that $F(X)=\Phi_L(X+n)$: a nonconstant rational polynomial has no nonzero period. At a site with block index $i$ assign the label-coordinate pair $(L,t)$ where $t=di+n$. Then $x=\Phi_L(t)$. Hence two distinct physical sites at the same level cannot have the same pair, regardless of whether $\Phi_L$ is globally injective. The successor in a run receives coordinate $t+d$ in the very same label.

## Comparing adjacent levels

Put $N=p(k-1)+s$, let $A$ be a hitting set at or below the putative optimum, $h=|A|$, and $\lambda=h-p+2\ge1$. We have $k(p-1)\le N\le pk$. Across all $d$-residues the number of full blocks exceeding one selected point, the total number of singleton runs and the number of selected points outside the singleton blocks are all $O(\lambda+d)$. To see this, the number of full blocks exceeds $N/k-d$, reserve one hit per full block, and count the excess. At most $O(H(\lambda+d))$ sites are outside runs with $H$ or more blocks.

At modulus $1$ use cutoff $R_0\ge R$ and at all other levels use $R$. Compare levels $d$ and $2d$, both powers of two. Write a child residue as $r'=r+d\gamma$, $\gamma=0,1$. At a common site the parent coordinate is twice the child coordinate plus $\gamma$. Their absolute block indices are therefore $i=2j+\eta$ with $\eta\in\{0,1\}$. If the respective physical polynomials are $P,Q$, either
$$
 P(2X+\eta)=Q(X)
$$
identically, or at most $5w$ common physical sites have that value of $\eta$ in this intersection. Each $j$ has a unique site on the child run. In the identity case, $Q(X/(2d))=P((X+d\eta)/d)$, so the two equivalence classes agree, their canonical shifts differ by exactly $d\eta$, and the recorded coordinates match as well.

In each child residue, parent run intervals and child run intervals are two ordered disjoint families. Over both lifts of each parent residue there are $O(\lambda+d)$ nonempty intersections in total. Thus different label-coordinate pairs at sites defined at both levels cost at most $O(w(\lambda+d))$. Undefined labels cost the same, apart from $O(R_0\lambda)$ once at the initial level.

For $d_j=2^j$ let $W^j_L$ collect all recorded coordinates in label $L$ and let $\mathcal D(X,Y)=\sum_L|X_L\triangle Y_L|$. Adjacent-level discrepancies in this metric cost at most twice the failed-site count by the preceding injectivity. The intrinsic translation $\mathcal D(W^j,W^j+d_j)$ is at most twice the number of long runs: only their terminal sites can lack a same-run successor. For a power of two $T$, write $J=\log_2 T$. Realize each integer $0\le u\le T$ by moving up these levels, applying the translation $d_j$ when its bit is present, and then returning through the levels at the common final displacement $u$. The triangle inequality gives
$$
 \mathcal D(W^0,W^0+u)\ll E_*:=R_0\lambda+wJ\lambda+w T.
$$
The number of initially undefined sites and the number of original label-coordinate disagreements with any single assigned level along this ladder are $O(E_*)$ as well, by summing the relevant failed-site counts. We will use the term original for level zero.

## Removing nonlinear curves

If $|W^0_L|\le T/2$, the average of $|W^0_L\cap(W^0_L+u)|$ over $1\le u\le T$ is at most $|W^0_L|^2/T$. Thus the total mass in these labels is $O(E_*)$. We next eliminate the remaining labels with degree at least two.

For an original label, $\Phi_L$ is an integer translate of an integer-valued polynomial. Its difference $Q(t)=k-(\Phi_L(t+1)-\Phi_L(t))$ is integer-valued. Within each original run, away from its final site, $Q(t)$ is nonnegative, and its sum on that run telescopes to the first offset minus the last, at most $k-1$. There are $O(\lambda)$ such runs. The total number of terminal sites or sites with $Q(t)>B$ is consequently $O(\lambda+k\lambda/B)$ for any $B>0$.

If $Q$ has degree $b\ge1$, at most $1+b(1+2 B^{1/b})$ integers $t$ satisfy $0\le Q(t)\le B$. Indeed, if there are $m>b$ such integers in increasing order, use every $l$th one for $l=\lfloor(m-1)/b\rfloor$ to obtain $b+1$ points with gaps at least $l$. Lagrange interpolation bounds the absolute value of the leading coefficient by $2^bB/(b!l^b)$. Its absolute value is at least $1/b!$ since the $b$th difference of an integer-valued polynomial is a nonzero integer. Hence $l\le2B^{1/b}$, proving the bound. For $B=T/32$, $b\le5w$ and $T\gg w^2$, this is less than $T/4$ for all large $k$ (use $2B+2$ for $b=1$, and $5w(1+2\sqrt B)+1$ otherwise). Each label of size above $T/2$ and degree at least two therefore has at least half its sites terminal or of large deficit. Their aggregate mass is $O(\lambda+k\lambda/T)$.

Now take $T$ the largest power of two at most $p/(Kw^2)$ and $R_0=\lceil32k/T\rceil$ with $K$ a large fixed constant. For fixed $g=k-p\ge0$, $p\sim k$. All the errors so far are
$$
 O(K w^2\lambda+p/(K w)).
$$
An original linear label with slope $e$ has a positive integer step $k-2k/R_0\le e\le k$ by the offset bound on its run. For $e<p$ every residue modulo $e$ must be struck, so the label has at most $h-e+1\le\lambda+2k/R_0<T/2$ sites. For $e>p$, a prime factor $q\le\sqrt k$ of $e$ exceeds $R_0$ by the complete-residue property of the run. All $q$-residues contain $\lfloor(p-1)/q\rfloor$ disjoint progressions; hence a single residue contains at most $\lambda+p/q+q<T/2$ sites. For the stated bounds on $s$, $\lambda\le s+O_g(1)=o(T)$. Thus outside the above error all sites have an original linear label of slope $p$. Such labels are precisely their physical columns modulo $p$, and their original label coordinates are ordinary row indices up to an integer translation depending only on the column.

## One final modulus

Put $M=C\sqrt{p/T}$ with a fixed sufficiently large absolute $C$, and take $d_0$ the largest power of two at most $T/(128M)$. It belongs to the proved dyadic ladder. Set $z=(p-1)/d_0$. For $F(v)=z/v$ the derivative varies on $[5M/4,7M/4]$ by order $z/M^2\to\infty$. At some $v_0$ there $F'(v_0)\equiv1/8\pmod1$. For $n=\lceil v_0\rceil$ and $0\le i\le7$, we have $F(n+i)=F(n)+iF'(v_0)+O(z/M^3)$. Since $z/M^3\le256/C^2$, choose $C$ to make the error less than $1/32$. Some one of the eight ideal fractional parts lies in $[1/16,3/16]$. Hence there is $m\in[M,2M]$ such that $d=m d_0\asymp T/128$ satisfies $(p-1)\bmod d<d/4$. We have $d<T/32$, $m=O(\sqrt K w)$, and $\lambda=o(d)$.

The initial $kd\lfloor(p-1)/d\rfloor$ sites give full blocks in every final residue. Their excess is bounded by $\lambda-1+((p-1)\bmod d)<d/2$, so there are fewer than $d/2$ nonsingleton full blocks across all these residues. To compare original slope-$p$ sites to the final level, remove the $O(E_*)$ discrepancies with level $d_0$. The agreeing parent runs are physically in one column each. In each intersection with a long final run, let $Q(j)$ be its physical polynomial and $c$ the parent column. If $Q$ is not identically $c$ in $\mathbb F_p[j]$, there are at most $5w$ common sites on this intersection. Indeed the denominators divide $\lfloor 5w\rfloor!$, and the full list of final block indices has length $<p$ since $d\gg1$ and $N\le pk$. The $d_0$-runs are replicated in $m$ residues each, so there are $O(m(\lambda+d_0)+\lambda+d)=O(m\lambda+d)$ intervals of intersection. The new short runs cost $O(w(\lambda+d))$ sites. Calling a site matched when the whole final long run lies in its original physical column, the unmatched mass among original slope-$p$ sites is therefore
$$
 U\ll E_*+w(m\lambda+d)=O(K w^2\lambda+p/(Kw)).
$$

Let $M_c\subset W^0_c$ consist of the matched coordinates in column $c$. If $M_c$ occupies at most $3d/4$ residue classes mod $d$, then for each $v\in W^0_c$ at least $(1/4-d/T)T$ translations $v+u$, $1\le u\le T$, avoid its matched residue classes. For fixed $u$ the number so lost, summed across columns, is at most a constant times $E_*+U$ by the translation estimate. Thus such columns have total mass $O(E_*+U)$. The map from label coordinates to physical sites is affine of slope $p$, invertible modulo $d$. Two remaining columns would share more than $d/2$ physical residues with matched representatives. Some shared residue has no nonsingleton complete block anywhere. The two representatives then lie in its same maximal run and force it into the same physical column. Consequently all but $O(Kw^2\lambda+p/(Kw))$ of $A$ lie in a single column.

Choose $K$ large and then $c$ small. For $g=0$ the outside mass is less than $p/(50\log p)$. Each missing column site would require at least $p/(40\log p)$ outside sites, by using all prime steps in $[p/4,p/3]$ toward the longer side and observing that an outside hit accommodates at most two such primes. Hence the full column is present. All $s$ columns of length $p$ are mandatory, and each choice of one full column and one point in every remaining mandatory column meets every progression. This gives the size and enumeration. For fixed $g\ge1$ choose the constants for outside mass less than $p/(50g\log p)$ instead. The prime-step test at each missing interior site, the size, the matching upper construction, and the equality structure then follow as in [LongPlateau.md](LongPlateau.md).

## All square intervals

For $N=k^2$ and $h=|A|$, put $\lambda=h-k+2$ and take $T$ the largest power of two at most $k/(K w)$. Set $R_0=\max(R,\lceil32k/T\rceil)$. If $\lambda\le c k/w^2$, the total error from small and nonlinear labels is $O(Kw^2\lambda+k/K)$, less than $k/2$ for appropriate absolute choices. Every linear label has integer slope $e\le k$ and satisfies $|W_L|\le h-e+1\le\lambda+2k/R_0<T/2$, since every residue modulo $e$ must meet $A$. All labels have now been excluded, contradicting $h\ge k$. This proves $f(k^2,k)\ge k+c'k/(\log k)^2$ for some absolute $c'>0$. Korsky explicitly reports a larger correction of order $k(\log\log k/\log k)^2$ claimed in earlier model work, with the proof omitted in his preprint. We establish the displayed weaker bound here with the weighted-curve argument. [Korsky, acknowledgements](https://arxiv.org/html/2606.01780v2#S4)

## A growing prime gap

For $g=k-p\ge1$ the exact composite plateau with its equality classification also holds if
$$
 (g+s+2)\big(g^2w^2+g^{3/2}w^3\big)\le c p,\qquad w=\log k ,
$$
for sufficiently small absolute $c$ and all sufficiently large $p$. In particular $g^3w^2\ll p$, which suffices for the multiplicity bound in the endpoint prime test.

Here take $R=\lceil10w\rceil+2$, $T=\lfloor p/(Kgw)\rfloor$, and stop the dyadic ladder at the largest power of two $D\le T/R$. A final digit up to $2R$ in units of $D$ represents all $1\le u\le T$, as in [PolynomialRectangle.md](PolynomialRectangle.md). With $R_0=\max(R,\lceil32k/T\rceil)$ the translation, initial, and large-deficit errors are
$$
 O((Kgw+w^2)\lambda+p/(Kgw)).
$$
Since the hypothesis implies $g\ll p^{1/3}w^{-2/3}$ and $p\sim k$, we have $T\gg\sqrt k$ and $\lambda=o(D)$. The same capacity argument removes the slopes $e\ne p$. For the last comparison use $M=C\sqrt{p/D}$, the largest dyadic $d_0\le D/(128M)$, and the same Taylor argument as above with $T$ replaced by $D$. This gives $m=O_K(\sqrt g\,w)$, $d=md_0\asymp D/128$, and $(p-1)\bmod d<d/4$. The required $d_0$ exists and tends to infinity: $D^{3/2}/\sqrt p\gg_K p/(g^{3/2}w^3)\to\infty$. All additional sites lost are $O(wm\lambda+wd)$, and the final matching argument applies with $T/d\gg R$. The initial hypothesis, $\lambda\le g+s$, and the order of choosing $K$ and $c$ give outside mass below $p/(50g\log p)$. The prime-step test, construction and equality classification now follow as before.
