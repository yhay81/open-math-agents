# A lossless rectangular lower bound below fixed sublinear powers

Let $p$ be the largest prime at most $k$, let $N=p(k-1)+s$ with $1\le s\le p$, and let $f(N,k)$ be the minimum number of holes hitting all ordinary $k$-term progressions. If $s/\sqrt k\to\infty$ and $s\le k^{1-\varepsilon}$ for fixed $\varepsilon>0$, then
$$
 f(N,k)\ge p+c_\varepsilon\,s^2/k .
$$
There is no condition on the gap $k-p$. More generally, write $w=\log k$ and define
$$
 V=C(w/\log w)^5,\qquad
 Z=4+\left\lceil\frac{4w}{\log(2+k/s)+\log w}\right\rceil .
$$
For absolute $c>0$, throughout $s/\sqrt k\to\infty$,
$$
 f(N,k)\ge p+c\min\left(\frac{s}{ZV},\frac{s^2}{kZ^2}\right).
$$
Here $C$ is the absolute local cutoff constant in [ShortRigidity.md](ShortRigidity.md). At the full rectangle $s=p$, the bound gives $f(pk,k)\ge p+c' p(\log\log k/\log k)^6$. The proof uses only the elementary complete-residue constraints, local affine rigidity and interpolation, without testing endpoints of a main column.

## Transfer

Suppose $A$ is a hitting set of size $h$, set $\lambda=h-p+2$, and choose a large fixed constant $K$. Take
$$
 R=\lceil K(V+kZ/s)\rceil,\qquad T=\lfloor s/K\rfloor,
 \qquad R_0=\max(R,\lceil32k/T\rceil).
$$
We may assume $\lambda\le c_0s/(ZR)$, since otherwise the claimed lower bound follows upon decreasing $c$. The constants below are independent of $K$. We have $R_0=O(R)$ and $T/R\to\infty$ uniformly. For the latter, when $s\le k^{3/4}$ use $Z=O(1)$ and $s^2/k\to\infty$; otherwise use $Z=O(w)$ and $s^2/k\ge\sqrt{k}$.

Let $B$ be the largest power of two at most $R$. Let $D$ be the largest power of two at most $T/R$. Use the moduli $1,B,B^2,\dots,B^m\le D$, and append $D$ if necessary. The final quotient may be smaller than $B$; every quotient $a$ is a power of two between $2$ and $B$. There are $O(Z)$ levels since $\log R\gg\log(2+k/s)+\log w$. The top digit in the mixed-radix representation of $t\le T$ is at most $2R$.

At $d=1$ label with the cutoff $R_0$, and at all other moduli use $R$. For $d$ and its successor $ad$, repeat the parent families of singleton-run intervals over their $a$ child residues. There are $O(a(\lambda+d)+\lambda+ad)$ intersections of ordered parent/child intervals, with total physical length at most $adN$. For different slopes the physical separation is at least $a d k R/8$, since $a$ is a power of two and the parent slope is odd. The slope label $(e,x\bmod e)$ at the site $x$ therefore fails to agree at these levels, including undefined sites on either side, on at most
$$
 O\big((a+R)\lambda+Rad+k/R\big)
$$
sites. The first level's extra $O(R_0\lambda)$ is counted once. These estimates use $N\le pk\le k^2$ and $N\ge k(p-1)$.

Use the same families of label coordinates $W^j_{(e,b)}$ and the total symmetric-difference distance as in [DyadicColumn.md](DyadicColumn.md). At each level the distance to the translate by that level's $d$ is at most twice the number of long runs, $O(\lambda+d)$. Translating by the required digit $v$ therefore costs $O(v(\lambda+d))$. Between levels use their own direct discrepancy estimate, once going up and once returning at common displacement $t$. The geometrically increasing moduli sum to $O(D)$, every digit is at most $2R$, and $RD\le T$. Uniformly for $1\le t\le T$,
$$
 \sum_L |W^0_L\mathbin\triangle(W^0_L+t)|
 \ll ZR\lambda+Zk/R+RD
 \ll c_0s+s/K .
$$
The number of initially unlabelled sites is $O(R_0\lambda)$ as well.

For $|W^0_L|\le T/2$, averaging its intersections with its $T$ translates leaves at least half its mass outside. The total mass in all such labels is $O(c_0s+s/K)$. Every initial slope $e<p$ is among these: all $e$ residue classes have a $k$-term progression and $|W^0_L|\le h-e+1\le\lambda+2k/R_0<T/2$. For slope $e>p$, a prime factor $q\le\sqrt k$ of $e$ must exceed $R_0$ by the complete-residue property of ordinary singleton runs. Each of the other $q-1$ classes contains $\lfloor(p-1)/q\rfloor$ disjoint $k$-term progressions. Thus $|W^0_L|\le\lambda+p/q+q<T/2$, since $s/\sqrt k\to\infty$. The only remaining labels have slope $p$ and size greater than $T/2$. They cover at most $2h/T=O(k/s)=o(s)$ distinct residues modulo $p$.

However each of $0,\ldots,s-1$ modulo $p$ contains a $k$-term progression of step $p$ and needs a hit. These classes, after removing the heavy columns, require at least $s-o(s)$ additional points of $A$, whereas the above bounds allow only $O(c_0s+s/K)$. Choose $K$ large and $c_0$ small. This is a contradiction. Finally $s/(ZR)$ is comparable, with fixed absolute constants, to the minimum in the displayed general bound. That minimum tends to infinity: for $s\le k^{3/4}$, $Z=O(1)$; in the complementary range $Z=O(w)$ and $s^2/k\ge\sqrt k$. Subtracting the additive $2$ in $\lambda$ changes only the constant for large $k$.
