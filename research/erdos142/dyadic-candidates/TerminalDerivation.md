# An asymmetric two-sheet terminal block for five quadratic samples

Use physical torus coordinates $(s,t)$, with $t$ in $[-1/2,1/2)$. Fix the height extension $e=1/64$, angular half-width $a=1/32$, and angular endpoint change $z=1/256$. Write $u=(s-1/4)/e$. All intervals below are open and their finitely many interfaces may be omitted.

* For $0<s<1/4-e/3$ use the single arc $|t|<1/8-l(s)$, where $l(s)=a(4/3-s/e)_+$.
* For $-1/3<u<1$ put $H(u)=a\min(1,4/3-u)$. Use the two arcs of half-width $H(u)$ centered at $c_0=1/8$ and $c_1=3/8$.
* Only for $-1/4<u<-1/6$ modify the two upper endpoints. Enlarge the $c_0$ arc to $(c_0-a,c_0+a+z)$ and shorten the $c_1$ arc to $(c_1-a,c_1+a-z/3)$. Both lower endpoints stay in place.

The unmodified area is $1/16+e(-1/12-16a/9+40a/9)=1/16$. Here $\int_0^{4/3}a(4/3-v)\,dv=8a/9$ and $\int_{-1/3}^{1}H(u)\,du=10a/9$. The modified strip contributes $e(2z/3)/12=1/294912$ of additional area. Thus the block area is exactly $18433/294912$.

**Height.** Write $s_i$ for five ordinary representatives of a torus quadratic. Their two third differences $B_0,B_1$ are integers. In an interval of width $L=1/4+e<1/3$, $B_0=1$ forces $B_1=-1$, and $B_1=-1$ forces $B_0=1$. Indeed if $B_0=1$, then $s_0+3s_2+3(L-s_1)+(L-s_3)=4e$. This gives $B_1\le-3L+12e<0$ and $B_1>-4L>-2$. Reversal proves the other implication. Reflection about the interval center gives the other signs. Hence negative fourth difference forces $(B_0,B_1)=(1,-1)$. In this case the even heights are at most $4e$, while both odd heights belong to the upper band, by applying both deficit equations. They satisfy

$$s_0+3s_2=e(3u_1+u_3),\qquad s_4+3s_2=e(u_1+3u_3).$$

Write $A_i=t_i$ at the even indices and $b=t_1,d=t_3$. Quadraticity gives $3b+d\equiv A_0+3A_2$ and $2(b-d)\equiv A_0-A_4$ modulo one. For distinct odd branch centers the left side of the second congruence lies within $4(a+z)<1/4$ of a half-integer, while the right side lies strictly within $1/4$ of zero. In a common branch the left side of the first congruence is near a half-integer. The distance is bounded by $3a(4/3-u_1)+a(4/3-u_3)\le l(s_0)+3l(s_2)$. This bound holds for modified arcs since $a+z<a(4/3-u)$ throughout their height interval. The even right side is strictly within $1/2-l(s_0)-3l(s_2)$ of zero, again impossible. Thus each block satisfies $\Delta^4s\ge0$.

**Angular sign in the modified strip.** Define $y=4(t-c_\tau)$ on upper branch $\tau=0,1$. Then $4t=1/2+\tau+y$. For five samples all in the modified strip, let $b_i=\Delta^3y_i$. They are integers and $b_i+\Delta^3\tau_i\equiv0\pmod4$. All $y_i$ lie in an interval of width $1/4+4z<1/3$. Consequently $\Delta^4y>0$ would force $(b_0,b_1)=(-1,1)$ by the preceding interval argument. Modulo four, $\Delta^3\tau_i\equiv-\tau_i-\tau_{i+1}+\tau_{i+2}+\tau_{i+3}$. Subtract the two congruences, or enumerate the 32 binary words: the only possibilities are $(0,0,1,0,0)$ and $(0,1,1,1,0)$. In particular $y_0<1/8+4z$ and $y_2<1/8-4z/3$. Hence $y_0+3y_2<1/2$, whereas $b_0=-1$ would give $y_0+3y_2=1+3y_1+y_3>1/2$. This proves $\Delta^4y\le0$.

For five points in the unmodified upper band, $y_i\in(-1/8,1/8)$ and the integer third differences of $y$ vanish directly. For five points in the lower band set $y=4t$. The original $t_i\in(-1/8,1/8)$ have integer third differences of magnitude less than one, so $y$ is an ordinary quadratic there as well. The common torus projection controlling positive-order differences is $(s,t)\mapsto(s,4t)$ in all three cases.

## Selecting a block for every sufficiently large dimension

Take $m$ coordinate pairs, write $n=2m$, and let $P=18433/294912$. Remove height strips of radius $1/m$ about the three chart boundaries $1/4-e/3,1/4-e/4,1/4-e/6$. This costs $O(1/m)$ per pair and leaves product measure $\gg P^m$. On the product select successively bins for $\sum s$, $\sum s^2$ and $\sum y$ of widths $1/16$, $m^{-8}$ and $1/16$, retaining the most populous bin each time. The three ranges have lengths $O(m)$, so these selections together retain measure $\gg P^m m^{-11}$.

For any five-term torus quadratic in this region, the nonnegative coordinate fourth differences of $s$ are integers. Their sum is less than $8/16<1$, so all vanish. The narrow height interval forces both third differences to be zero, as two equal nonzero third differences are impossible by the interval calculation above. Thus the real height vector has the form $S_i=U+V(i-2)+W(i-2)^2$. Set $H_i=\|S_i\|^2$, $w=m^{-8}$. The identities

$$24\|W\|^2=\Delta^4H_0\le8w,\qquad (H_0+H_4-2H_2)/8=\|V\|^2+2\langle U,W\rangle+4\|W\|^2$$

imply $\|V\|^2\le w/4+2\sqrt{mw/3}$ since $\|U\|\le\sqrt m$. Hence $\max_i\|S_i-S_0\|=O(m^{-7/4})<1/m$ for all sufficiently large $m$. Each coordinate stays in a single one of the three angular charts. All its angular fourth differences are nonpositive integers, so the bin for $\sum y$ now forces every one to be zero. On the modified chart the two third differences of $y$ are then both zero by its width $<1/3$. The other two charts were already real-quadratic. If the input was linear, the heights and the unmodified lower angular representatives $t$ have integer second differences of magnitude $<1$. Upper-chart $y$ also has integer second differences of magnitude $<1$ since its range width is $<1/2$. The real output vector $(s,y)$ therefore has degree at most the actual input degree in both cases. The offsets $4t-y=0$ or $1/2+\tau$ are constant modulo one across each coordinate's samples.

## Terminal integer bound

Let $R_{5,2}(M)$ be the largest size of a subset of $[M]$ containing no five-term nonconstant polynomial progression of degree at most two, with repeated values allowed. On the selected region the squared norm $E=\|(s,y)\|^2$ of the $n$ entries has range $O(n)$. Split it into bins of width at most $\delta=c n M^{-2/n}$, for a sufficiently small absolute $c>0$, retaining one of relative measure $\gg M^{-2/n}$. For a polynomial input of actual degree $t\in\{1,2\}$ represented by integer values $f(0),\ldots,f(4)\in[M]$, let $q=\Delta^t f(0)$. This is a nonzero integer with $|q|\le2M$. If all the torus samples $u+f(i)\theta$ are retained, their real output vectors $Y_i$ satisfy

$$\binom{2t}{t}\|\Delta^tY_0\|^2=\Delta^{2t} E_0\le 2^{2t-1}\delta.$$

The torus image of $\Delta^tY_0$ is $q$ times the image of $\theta$ under the common coordinatewise map $(s,t)\mapsto(s,4t)$. This has Haar law for any fixed nonzero $q$ and Haar-uniform $\theta$. The projection of the real $n$-ball of squared radius $O(\delta)$ has measure at most $(C\delta/n)^{n/2}$. Taking $c$ small gives $4M(C\delta/n)^{n/2}<1$. Some slope avoids all the bad multiples. Averaging $u$ for this slope proves

$$R_{5,2}(M)/M\gg P^{n/2}n^{-11}M^{-2/n}$$

for sufficiently large even $n$ in the optimizing regime. Inserting this estimate as the label layer of the outer five-term interval construction with width $2/3$ gives a leading coefficient in binary dyadic units

$$3\bigl(4\log_2(3/2)\,[-\tfrac12\log_2 P]\bigr)^{1/3}=5.017928011035185\ldots.$$

Indeed at outer dimension $d$, with $N=2^j$, use label range $M=\lceil C N^{2/d}\rceil$ and band step $d/M$, as allowed by the Euclidean ball volume bound. The three exponential costs are $d\log_2(3/2)$, $n[-\frac12\log_2 P]$, and $4j/(dn)+O(1)$. Choosing $d,n$ nearest to the continuous optimum, with $n$ even, gives the coefficient displayed. Both dimensions have order $j^{1/3}$, so all gate costs are polynomial in $j$. The corresponding previous block had $P=1/16$ and coefficient $5.017960740517966\ldots$.

## The tapered endpoint and an explicit polynomial factor

The stronger version uses $e=3/52$, $a=1/32$ and the same lower single arc and upper $H$. Apply the asymmetric change on the entire upper range with $z(u)=a(1/3-u)_+$. Both branch lower endpoints equal $c_\tau-H(u)$, and the upper endpoints are $c_0+H(u)+z(u)$ and $c_1+H(u)-z(u)/3$. The net area is now

$$P_*=1/16+(2e/3)\int_{-1/3}^1z(u)\,du=1/16+4ae/27=235/3744.$$

For the height proof, all even heights in a negative configuration are strictly below $4e=1/4-e/3$. All the odd heights lie strictly above that same seam. The angular radius bound on all upper arcs is now $H(u)+z(u)\le a(4/3-u)$, and $4\max(H+z)\le5/24<1/4$, so the previous two angle congruences still give the height sign. The following identity simplifies the sign analysis for an arbitrary five-term sequence in an interval of width $L\le1/3$ when both third differences are integers. Their sum is $-x_0+2x_1-2x_3+x_4$ of magnitude strictly less than $3L\le1$, hence they are opposites. Their individual magnitudes are strictly below $4L<2$. This applies to the heights, and it also applies to the upper $y$ coordinates, whose total possible range has width at most $1/4+4\max z=1/3$.

For $m$ pairs, trim the height seam by $1/m$ and each angular endpoint by $1/m$ in the physical coordinate $t$. The product mass remains $\gg P_*^m$. Under its normalized product law, each of the four statistics $\sum s_j,\sum s_j^2,\sum y_j,E$ is a sum of independent uniformly bounded terms. Chebyshev and a union bound place at least half the mass where all four lie in respective intervals of length $C\sqrt m$. Use bins of widths $1/16$, $w=\gamma m^{-5}$, and $1/16$ for the first three, with an absolute $\gamma>0$ sufficiently small. They retain a fraction $\gg m^{-13/2}$, while $E$ remains inside its concentration interval.

The preceding vector identities for the heights now give $\max_i\|S_i-S_0\|\le C'\gamma^{1/4}/m$ for $0<\gamma\le1$ and all sufficiently large $m$. Choose $\gamma$ so that this is inside the seam margin and $|z(u_i)-z(u_0)|<1/m$ in each coordinate of an upper-chart trajectory. This uses the fixed Lipschitz constant $a/e$ in physical height. In the prohibited branch case $\tau_0=0,\tau_2=1$, the trimmed endpoints give

$$ y_0+3y_2\le1/2+4(z(u_0)-z(u_2))-16/m<1/2,\qquad 1+3y_1+y_3>1/2.$$

The comparison only uses $H\le a$, so it holds across the internal height $u=1/3$ as well. The angular sign, its exact vanishing after the angular sum bin, and preservation of both possible actual degrees follow as before.

Finally select an $E$ bin of width at most $c m M^{-1/m}$, retaining a fraction $\gg\sqrt m M^{-1/m}$ in the optimizing regime. The ball argument gives

$$R_{5,2}(M)/M\gg P_*^m m^{-6} M^{-1/m}\gg (\log M)^{-3}2^{-2\sqrt{\log_2(1/P_*)\log_2 M}},$$

where the last estimate uses $m$ nearest to $\sqrt{\log_2 M/\log_2(1/P_*)}$. For the known outer linear block with $a_1=\log_2(3/2)$, use dimension $d$ and $M=\lceil C 2^{2j/d}\rceil$. The outer hinge shell contributes $d^{-3/2}$. Its exponential cost and the inner cost sum to $a_1d+2\sqrt{2\log_2(1/P_*)j/d}+O(1)$. Rounded $d\asymp j^{1/3}$ minimizes the sum up to $O(1)$. Since $\log M\asymp j^{2/3}$, the two polynomial terms give $j^{-1/2}j^{-2}$. In particular

$$r_5(2^j)\gg2^j j^{-5/2}2^{-A_*j^{1/3}},\qquad A_*=3\bigl(2\log_2(3/2)\log_2(3744/235)\bigr)^{1/3}=5.015386784314648\ldots.$$

## Capped widths with a linear height budget

Retain $e=3/52$ and the physical height seam $s=1/4-e/3=4e$. Define
$$
 B=\frac{\sqrt{106}}{144},\qquad C=\frac{5/36+2B}{3},\qquad
 g(v)=\tfrac12(C-Bv)_+,\qquad K(u)=C-Bu .
$$
For $0<s<4e$ use the lower arc $|t|<1/8-g(s/e)$. In the upper band $-1/3<u=(s-1/4)/e<1$, set
$$
 L(u)=\min(K(u)/2,1/24),\qquad
 R(u)=\min\bigl(L(u),(1/4-5L(u))/3\bigr).
$$
Use $(c_0-L,c_0+L)$ and $(c_1-L,c_1+R)$, where $c_0=1/8$, $c_1=3/8$. All widths are positive. In fact $0<C-B<1/16<1/12<C+B/3$, $C/B<4$, $C<1/4$, and $L\le1/24$.

**Height and angle signs.** In a forbidden negative height configuration, the even heights are lower and the odd heights upper, as above. Distinct odd branches put $2(t_1-t_3)$ within $4\max L\le1/6$ of a half-integer, whereas $t_0-t_4$ is within $1/4$ of zero. For a common odd branch the angular error in $3t_1+t_3$ is at most
$$
 3L(u_1)+L(u_3)\le 2C-\tfrac B2(3u_1+u_3)
 \le g(s_0/e)+3g(s_2/e).
$$
The last inequality uses $s_0+3s_2=e(3u_1+u_3)$. The two sides of $3t_1+t_3\equiv t_0+3t_2$ therefore cannot agree. This proves the required nonnegative fourth height difference. The preceding two height shells force each coordinate's height spread $\rho=\max_i |s_i-s_0|$ to be at most $C_0\gamma^{1/4}/m$.

Again take the upper lift $y=4(t-c_\tau)$. Its global range is inside $(-1/6,1/6)$, so positive angular fourth difference requires $b_0=-1$, $b_1=1$, and only the two branch words above are possible. In each, the even branches at 0 and 2 are 0 and 1. Trimming all physical angular endpoints by $1/m$, the identity $y_0+3y_2=1+3y_1+y_3$ would require
$$
 L(u_0)+3R(u_2)+3L(u_1)+L(u_3) \ \ge\ 1/4+8/m .
$$
But $5L+3R\le1/4$ everywhere. The functions $L,R$ are Lipschitz in $u$ with constants $B/2,5B/6$ respectively, including their breakpoints. The left side is at most $1/4+(9B/(2e))\rho$. Fix $\gamma$ small enough to put this below $1/4+8/m$ and to keep each trajectory on one side of the height seam. This proves the angular sign and all previous terminal conclusions. There is no angular-chart change at the breakpoints of $L$ or $R$.

**Area.** The upper width sum $3L+R$, expressed as a function of $K$, is
$$
 F(K)=
 \begin{cases}
 2K,&K\le1/16,\\
 2K/3+1/12,&1/16\le K\le1/12,\\
 5/36,&K\ge1/12 .
 \end{cases}
$$
The area is $P=1/16+eJ$, since the lower band has length $1/4-e/3$, and integrating $2g(s/e)$ removes $eC^2/(2B)$. For $p=1/16$, $q=1/12$, $a=C-B$ and $b=C+B/3$ this gives
$$
 J=-\frac1{12}-\frac{C^2}{2B}
   +\frac{p^2-a^2+(q^2-p^2)/3+(q-p)/12+(5/36)(b-q)}{B}
   =\frac{12-\sqrt{106}}{216}.
$$
Thus $P=(246-\sqrt{106})/3744=0.06295522699225775\ldots$, strictly larger than $235/3744$, because $106<11^2$. The trims still cost $O(1/m)$ per pair and all four statistics used in the concentration argument stay bounded in each pair. The terminal bound keeps its factor $(\log M)^{-3}$, and the outer bound becomes
$$r_5(2^j)\gg 2^j j^{-5/2}2^{-A j^{1/3}},\qquad
A=3\left(2\log_2(3/2)\log_2\!\frac{3744}{246-\sqrt{106}}\right)^{1/3}
=5.013578754314634\ldots .$$

### Using the forced central branch

In fact the angular chart admits global width $1/2$ in $y$. With $b_i=\Delta^3 y_i$ integral and all chart points interior, this gives $b_i\in\{-1,0,1\}$. If $b_1>b_0$, reverse time if necessary to obtain $b_0=-1$, $b_1\in\{0,1\}$. Under reversal the differences become $(-b_1,-b_0)$. Since
$$b_i-\tau_i-\tau_{i+1}+\tau_{i+2}+\tau_{i+3}\equiv0\pmod4,$$
one necessarily has $\tau_2=1$. Indeed if $\tau_2=0$, the first congruence forces $\tau_0=\tau_1=0,\ \tau_3=1$. The second then gives $b_1+1+\tau_4\equiv0\pmod4$, impossible. In all cases the same four-term obstruction $5L+3R\le1/4$ therefore rules out $b_0=-1$, with the same Lipschitz error and trim bounds as above. If $b_1=b_0$, both are zero because $|b_0+b_1|<3/2$. When the input is linear, each upper second difference is an integer of magnitude strictly below $2(1/2)=1$.

Set $L=\min(K/2,1/16)$, keeping the same expression for $R$. At high budgets the right endpoint of the second arc falls to the left of its center, by at most $1/48$. The actual interval length $L+R$ stays positive, and $|R|\le L$ gives the same height error estimate. The strict open endpoints also give $|2(t_1-c_{\tau_1})-2(t_3-c_{\tau_3})|<4\max L\le1/4$ in the distinct-branch height check. All lifted upper angles lie in $(-1/4,1/4)$.

The resulting width sum is $\min(2K,\,2K/3+1/12,\,1/6)$. The breakpoints are $p=1/16$ and $q=1/8$. Choose
$$B=\frac{\sqrt{22}}{48},\quad C=\frac{2B+1/6}{3},\quad
a=C-B<p<q<b=C+B/3.$$
Here $a>0$ and $g$ has support ending at $C/B<4$. With $S=1/6$, integration gives the same expression for $J$ as above with plateau $S$ replacing $5/36$. Indeed $T=p^2+(q^2-p^2)/3+(q-p)/12-Sq=-1/128$ and
$$J=S-\tfrac1{12}-\tfrac{B}{3}+(T+S^2/6)/B
=\frac{6-\sqrt{22}}{72}.$$
The terminal area and five-term leading coefficient consequently improve to
$$P=\frac{84-\sqrt{22}}{1248}=0.06354934634629533\ldots,\quad
A=3\bigl(2\log_2(3/2)\log_2(1/P)\bigr)^{1/3}
=5.007895822835274\ldots .$$

### A finite angular check up to $L=1/10$

The same two branches admit $L(u)=\min(K(u)/2,1/10)$, again with $R(u)=\min(L(u),(1/4-5L(u))/3)$. The second arc has positive length throughout, including at $L=1/10$, where $L+R=1/60$. Every angular displacement from the designated branch center has magnitude at most $L$. The trim by $1/m$ at both endpoints is taken in the physical angle. Once all height deviations are at most $\rho$, take $\gamma$ so small that $\rho\max(B/(2e),5B/(6e))<1/m$. Each physical displacement now belongs to its branch's untrimmed open interval at the *same* height parameter $u_0$, regardless of the actual sample height. It suffices to work with this common $L,R$.

At a fixed height, define the matrix $D$ with columns $(-1,0),(3,-1),(-3,3),(1,-3),(0,1)$. For a binary branch word $\tau$, its physical displacements $\delta_i=t_i-c_{\tau_i}$ lie in $(-L,L)$ when $\tau_i=0$ and $(-L,R)$ when $\tau_i=1$. Thus the integer pair $b=(\Delta^3 y_0,\Delta^3 y_1)$ lies in the open two-dimensional image of the box under $4D$. Its third-difference congruence is $b+D\tau\equiv0\pmod4$. Also $\lVert b\rVert_\infty<3.2$, as $|y_i|<0.4$ and the positive third-difference coefficients sum to four.

For each of the ten signed normals perpendicular to the five columns of $D$, the strict support inequality is
$$n\cdot b<4\sum_{i=0}^4\sup_{\delta_i\in I_{\tau_i}}(n\cdot D_i)\delta_i.$$
The upper bound is affine in $L$ on $(0,1/32)$ and on $(1/32,1/10)$. Intersect these strict one-variable affine inequalities for each of the 32 words and each congruence-compatible integer pair in $[-3,3]^2$ with $b_1\ge b_0$ and $b\ne(0,0)$. All 88 tests, counting both parameter intervals, yield an empty intersection. The endpoints are also covered: strict feasibility of a specific pair against all ten normals at a closed endpoint would persist on one adjacent open subinterval. The exact calculation is reproduced by the standard-library script [check_terminal_words.py](check_terminal_words.py). The exclusion uses only necessity of the ten support inequalities. For a positive control just above $L=1/10$, the pair $(-1,2)$ and word $00011$ satisfy all ten strictly. These directions are the facet normals of the box's two-dimensional image, so the control is genuinely feasible.

Consequently $b_1\le b_0$ in each coordinate, with equality only if $b_0=b_1=0$. After selecting the shell for $\sum y$, every lifted angular trajectory is an ordinary quadratic. For an actual degree-one input the constant real second difference $k$ is integral: $y_i=4t_i-1/2-\tau_i$ in the upper chart. The equalities $y_0+y_4-2y_2=4k$ and $\max y_i-\min y_i<0.8$ imply $k=0$. This verifies degree preservation even with the wider angular intervals.

For the mixed-branch height obstruction one must use the lower shrinkage, since $4L$ can exceed $1/4$. Write $T=u_1+u_3$. The two height identities give $(s_0+s_4)/e=4T-6s_2/e\le4T$. Thus
$$g(s_0/e)+g(s_4/e)\ \ge\ (C-2BT)_+.$$
Choosing $C\le1/6$ gives $2C-BT\le1/4+(C-2BT)_+$: in either linear piece the least slack occurs at $BT=C/2$. Therefore
$$
 2(L(u_1)+L(u_3))\le 2C-BT\le1/4+g(s_0/e)+g(s_4/e).
$$
This separates the mixed-center congruence from $t_0-t_4$ by the strict open endpoints. The common-center height proof continues to use only $L\le K/2$.

Take $B=\sqrt{1238}/240$ and $C=1/6$. The upper width sum has breakpoints $p=1/16,q=1/5$ and plateau $S=13/60$: it equals $\min(2K,2K/3+1/12,S)$. The endpoints obey $0<C-B<p<q<C+B/3$ and $C/B<4$. In the preceding integral calculation, $T=p^2+(q^2-p^2)/3+(q-p)/12-Sq=-51/3200$. Consequently
$$J=2C+S/3-1/12-B+(T-3C^2/2+SC)/B
=29/90-\sqrt{1238}/120.$$
The verified area and leading coefficient at $e=3/52$ are
$$P=\frac{506-3\sqrt{1238}}{6240}=0.06417377043035977\ldots,\qquad
A=3\bigl(2\log_2(3/2)\log_2(1/P)\bigr)^{1/3}
=5.00196626353893\ldots .$$

**Sharpness of the height restriction for this profile.** Consider $1/6<C<1/4$, $B>0$, $C/B<4$, still at $e=3/52$. There is an explicit violating progression even when the exact one-sided second-branch widths are used. Put
$$
 u=C/(4B),\qquad s_1=s_3=1/4+eu,\qquad s_2=ev,\qquad
 s_0=s_4=e(4u-3v),
$$
where $v>0$ is sufficiently small. The three even heights lie strictly inside the lower height range, while $0<u<1$. Their end shrinkage is $g(s_0/e)=3Bv/2$. At the common odd height $L=\min(3C/8,1/10)>1/16$ and $R>-L$. Choose
$$\max\{1/16+3Bv/4,-R\}<\eta<L,$$
and let the five physical angles be
$$(-1/4+2\eta,\ 1/8+\eta,\ 0,\ 3/8-\eta,\ 1/4-2\eta).$$
All five belong to the prescribed open arcs. The odd branches are different, and $3t_1+t_3\equiv t_0+3t_2$ and $t_1+3t_3\equiv t_4+3t_2$ hold modulo one. The angles therefore form a torus quadratic. The two third differences of the height are exactly $(1,-1)$, so the height also forms a torus quadratic, of negative fourth height difference. This excludes every $C>1/6$ in the parameter range above.

Even if the height restriction were discarded, at fixed $e$ the relaxed area cannot reach the leading coefficient $5$ with this affine budget. The full expression for $J$ is concave in $(C,B)$: the lower loss is the integral of a positive part of an affine function, and upper gain is the integral of a minimum of affine functions. Its stationary point has $B^2=701/28800$, $C=(2B+13/60)/3$, and $0<C-B<1/16<1/5<C+B/3$, so the interior integral formula applies there. Completing the square in $C$ gives $J=2/15-B/3-(701/86400)/B$ on its optimal $C$ line, maximized at this $B$. The formal relaxed area is $0.06419178037600992\ldots$ and the corresponding leading coefficient is $5.001795889955195\ldots$. The explicit progression above shows why the relaxed optimum is infeasible.

### A nonlinear profile with leading coefficient below five

Keep $e=3/52$, the lower height band $0<s<4e$ and the upper offset $-1/3<u=(s-1/4)/e<1$. Interpolate both of the following lists linearly between successive heights; the values in the table are numerators with common denominator $249568$.

|width|first height|grid spacing|successive numerators|
|---|---:|---:|---|
|$g(v)$|$0$|$1/6$|23755, 17898, 14105, 10936, 8079, 5222, 2437, 0|
|$L(u)$|$-1/3$|$1/6$|31196, 31196, 23755, 17562, 13865, 10792, 7799, 5222, 2437|

Set $g(v)=0$ for $7/6\le v\le4$. The lower physical angle is in $(-1/8+g(s/e),1/8-g(s/e))$. At $-1/3<u<0$ use just the arc $(1/8-L(u),1/8+L(u))$. At $0<u<1$ use both previously described arcs with widths $L(u)$ and $R(u)=\min(L(u),(1/4-5L(u))/3)$. Omit both height interfaces. On the one-arc region $L\le1/8$; on the two-arc region $L\le1/10$.

To exclude a negative fourth height difference, reverse the five terms if necessary to write $x=u_1\ge z=u_3$. Reversal preserves the fourth difference and sends third differences $(1,-1)$ into themselves. Write $y=s_2/e$, $a=s_0/e=3x+z-3y$, $d=s_4/e=x+3z-3y$. The domain is
$$-1/3\le z\le x\le1,\qquad 0\le a,d\le4,\quad 0\le y\le4/3.$$
For all such triples the table satisfies
$$3L(x)+L(z)\le g(a)+3g(y),\qquad
2L(x)+2L(z)\le1/4+g(a)+g(d).$$
The first inequality excludes equal odd-angle branches by $3t_1+t_3\equiv t_0+3t_2$. The second excludes different odd-angle branches by $2(t_1-t_3)\equiv t_0-t_4$. The first inequality needs only the displayed orientation: either one of the third-difference relations suffices to exclude an angular quadratic. All pointwise angular inclusions are strict.

To check these two continuous inequalities, cut this three-dimensional domain by the grid planes in the five forms $x,z,y,a,d$ and its orientation boundary $x=z$. Each expression is affine on every resulting polytope. The standard-library script [check_bent_terminal.py](check_bent_terminal.py) enumerates every three-plane intersection by Cramer's rule, retains 1735 distinct feasible vertices and checks both signs exactly. The maximum integer residuals are $0$ and $-16368$ after multiplying by $24\cdot249568$.

Trim both fixed height interfaces $s=4e$ and $s=1/4$ and the moving angular endpoints by $1/m$. The height shells and the bounded Lipschitz constants again put any surviving five-tuple inside fixed-height open arcs for each coordinate. In the negative offset region there is only a single physical arc of width at most $1/4$; the integer third differences in its physical angle vanish directly. Use the lift $y=4(t-1/8)$. The positive offset region uses the two-arc angular certificate of the preceding section. The lower band and both upper regions share the torus projection $(s,t)\mapsto(s,4t)$ for positive-order differences. Thus the rest of the transfer and its factor $j^{-5/2}$ apply unchanged.

The upper-band angle measure is exactly $2L$ at negative offsets and $\min(4L,4L/3+1/12)$ at positive offsets. Its latter breakpoint is the grid point $u=2/3$ where $L=1/32$. Exact trapezoidal integration gives
$$
 J=-1/12-2\int_0^4g(v)\,dv+\int_{-1/3}^0 2L(u)\,du+
 \int_0^1\min(4L(u),4L(u)/3+1/12)\,du=\frac{79991}{2246112},
$$
and hence
$$P=\frac{2513279}{38932608}=0.06455460163367427\ldots,\qquad
A=3\bigl(2\log_2(3/2)\log_2(1/P)\bigr)^{1/3}=4.998371293839523\ldots<5.$$
The same script bounds $A<4.9984$ using rational upper and lower remainders for the logarithm series. This is a five-term lower bound on integer progression-free sets.

Two finer profiles use the same proof. Supply [bent12.json](bent12.json) or [bent24.json](bent24.json) as an argument to the same verifier. Their integer lists give successive angular widths with denominator $100000$, at grid spacing $1/n$. The one-arc range ends at $-1/3+\mathrm{cutoff}/n$. The verifier integrates exactly even if the piecewise formula changes slope strictly between grid nodes.

|Spacing|End of one-arc range|Vertices|Exact area|Leading coefficient|
|---|---:|---:|---:|---:|
|$1/12$|$-1/12$|11981|$1633269821/25272000000$|$4.99768362353377\ldots$|
|$1/24$|$-1/24$|88729|$5744171/88800000$|$4.997128904369332\ldots$|
