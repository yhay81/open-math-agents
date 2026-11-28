# Short, common finite differences for modular polynomial progressions

Fix integers $D,m\ge1$. Put
$$
\kappa_D(m)=\max_{\alpha\in\mathbb R/\mathbb Z}\min_{1\le p\le m}\|p^D\alpha\|,\quad
\lambda=\frac{1-\kappa_D(m)}{2^{D-1}},\quad
C(z)=\mathop{\rm lcm}_{1\le p\le m}(z^p-1),\quad M_0=\deg C=\sum_{p\le m}\varphi(p).
$$
Choose the monic least common multiple. Set $k_0=1+2DM_0$, $L=\operatorname{lcm}(1,\ldots,m)$ and $Q=L^D D!$. For all large dimensions $d$ there is a measurable subset $S\subset(0,\lambda)^d\subset\mathbb T^d$ with
$$ |S|\gg_{D,m}\lambda^d d^{-4D-1}. $$
Whenever a torus polynomial sequence of degree at most $D$ has its first $k\ge k_0$ points in $S$, for fixed $k$, the coordinatewise real representatives of their $Q$-multiples form an ordinary real vector polynomial sequence of degree at most $D$. A torus polynomial sequence here has vanishing $(D+1)$st finite difference, equivalently is a sum of binomial polynomials with torus coefficients. All constants below may depend on $D,m,k$, independent of $d$.

## A local degree-$D$ step

For each coordinate of the sequence let $\alpha\pmod1$ be its constant $D$th unit-step difference. Choose $1\le p\le m$ with $\|p^D\alpha\|\le\kappa_D(m)$. On $x_i\in(0,\lambda)$ one has $|\Delta_p^D x_i|<2^{D-1}\lambda$, because the positive and negative coefficients of this difference have sums $2^{D-1}$. The difference is congruent to $p^D\alpha$ modulo 1. Since $2^{D-1}\lambda\le1-\|p^D\alpha\|$, it must equal its least absolute representative $\delta$. A tie at distance $1/2$ when $\kappa_D(m)=1/2$ is impossible for a sampled progression by the strict interval bound. Thus every residue subsequence modulo $p$ is an ordinary real polynomial in its stride index of degree at most $D$, with common leading coefficient $\delta/D!$.

Extend each residue subsequence to all nonnegative times using its real polynomial. There are at least $D+1$ known positions in each residue, since $M_0\ge m$ and $k\ge2DM_0+1$. The extension is congruent to the original torus polynomial at all times, by initial agreement and the $(D+1)$st-difference recurrence. Different coordinates may use different $p$.

## A scalar recurrence controls all coordinates

Write $X(n)$ for the extended real vector and $H(n)=\|X(n)\|^2$. Write $E$ for the time-shift operator. On any coordinate extended with stride $p$, one has for **every** $n$
$$ (E^p-1)^{2D}X_j(n)^2=\binom{2D}{D}\delta_j^2. $$
The right-hand side is constant even between residue classes. Thus $b(E)=(E-1)C(E)^{2D}$ annihilates $H$, by polynomial divisibility and addition over coordinates. It also annihilates constants. Its degree is exactly $k_0$, its leading coefficient is 1, and it depends only on $D,m$.

Suppose $H(0),\ldots,H(k-1)$ belong to one interval of width $w=d^{-4D}$. The first $k_0$ values of $H(n)-H(0)$ have absolute value at most $w$. Forward iteration of this monic recurrence a fixed number of times gives $|H(Lj)-H(0)|\ll_{D,m}w$ for $0\le j\le 2D$.

The real vector $P(j)=X(Lj)$ is an ordinary polynomial of degree at most $D$, since every chosen stride divides $L$. Interpolation of the scalar polynomial $h(j)=\|P(j)\|^2-H(0)$ at $0,1,\ldots,2D$ bounds each of its coefficients by $O_{D,m}(w)$. As $H(0)\le d$, it follows that $\|P(t)\|\ll\sqrt d$ for all real $0\le t\le T=(d/w)^{1/(2D)}$, using the real polynomial extension. Interpolation of the vector $P$ at the equally spaced points $0,T/D,\ldots,T$ now bounds the norm of its coefficient of degree $j\ge1$ by $O_{D,m}(\sqrt d/T^j)$. Therefore
$$ \max_{0\le j\le D}\|X(Lj)-X(0)\|\ll_{D,m}\sqrt d/T=o(1/d). $$

## Removing the finite kernel

For each original time $i<k$, interpolation at $0,L,\ldots,DL$ expresses a scalar real polynomial of degree at most $D$ at $i$ as a linear combination of its sampled values with coefficients
$$ c_r(i)=\prod_{\substack{0\le a\le D\\a\ne r}}\frac{i-aL}{(r-a)L}. $$
They sum to 1 and $Q c_r(i)$ are integers. Choose any real binomial-polynomial lift of the original torus polynomial (it can differ from $X$ as a real lift). Applying interpolation before reduction modulo one proves the congruence
$$ Q(X(i)-X(0))\equiv \sum_{r=0}^D Q c_r(i)\bigl(X(Lr)-X(0)\bigr)\pmod{\mathbb Z^d}. $$
The right side has norm $o(1/d)$ uniformly in $i<k$.

To construct $S$, restrict each original coordinate $x$ to $(0,\lambda)$ with $\{Qx\}\in(1/d,1-1/d)$. The removed coordinate measure is at most $2/d$, since multiplication by $Q$ preserves Haar measure. The product of the retained regions has measure $\gg_{D,m}\lambda^d$. Partition the possible $H$ values in $[0,d]$ into intervals of width at most $w$. Some slice $S$ has the claimed measure. In a sequence from $S$ the real representatives of $QX(i)$ all differ from those of $QX(0)$ by $o(1/d)$ in supremum norm, by the congruence and the seam exclusion. If the input has actual degree $t\le D$, the $(t+1)$st differences of the output are integer vectors. Subtracting the common initial vector before taking a positive-order difference bounds each coordinate by $2^{t+1}o(1/d)<1$, so those differences vanish. The resulting ordinary lift therefore also preserves the actual degree bound $t$. This proves the straightening assertion.

## First thresholds

For $D=1$, Dirichlet gives $\kappa_1(m)=1/(m+1)$, attained at $1/(m+1)$. Five terms allow $\lambda=2/3$, nine allow $3/4$, and thirteen allow $4/5$. For any $D$, $\kappa_D(2)=2^{D-1}/(2^D+1)$: more generally $\max_t\min(\|t\|,\|qt\|)=q/(2(q+1))$ for even $q$, by considering $0\le t\le1/2$ and splitting at $q/(2(q+1))$. Thus $D=2,k=9$ permits the intermediate quadratic block $(0,3/10)^d$; $D=4,k=17$ permits $(0,9/136)^d$. These blocks have an ordinary polynomial lift for subsequent Rankin layers. For a genuine degree-$D$ progression in a terminal layer, applying $C(E)^{2D}$ to the shell statistic directly bounds $\sum_j\delta_j^2$, since the individual resulting constants are $\binom{2D}{D}[(C(z)/(z^{p_j}-1))(1)]^{2D}\delta_j^2$, all positive multiples of $\delta_j^2$.

## Sparse stride choices

Every step of the proof also holds for an arbitrary nonempty finite stride set $J\subset\mathbb N_{>0}$, using $C=\operatorname{lcm}_{p\in J}(z^p-1)$ and $L=\operatorname{lcm}_{p\in J}p$. Its degree equals the sum of $\varphi(r)$ over all positive divisors of members of $J$. The maximum defining $\kappa_D(J)$ can be computed with integers: on $[0,1/2]$, each $\|p^D t\|$ is piecewise affine with slopes $\pm p^D$ and integer intercepts. A maximum of their pointwise minimum occurs at an endpoint, a cusp of an individual function, or an equality of two nonparallel affine pieces. Thus it suffices to check fractions with denominator $p^D+q^D$ or $|p^D-q^D|$ for $p,q\in J$ (positive denominators only). Cusps are included by setting $p=q$. When $D=2$ the choices $J=\{1,2,5\}$ and $J=\{1,2,4,5\}$ give widths $4/13$ at $k=25$ and $17/52$ at $k=33$. [Exact return-radius evaluator](stride_cover.py)

At $k=9$, using widths $3/4$ (linear outer layer), $3/10$ (quadratic middle layer), and $1/16$ (quartic terminal layer) gives the iterated leading coefficient $4(8\log(4/3)\log(10/3)\log16)^{1/4}=6.65941714837\ldots$ in natural-log units under the usual annulus-to-polynomial-avoidance transfer. At every fixed $k$ the polynomial factors in the straightening step have zero effect on this leading coefficient.

## Sharpness for fixed quadratic moment stencils in the linear case

Suppose $B$ is an open interval of length strictly greater than $(m-1)/m$ in the representative line, and suppose a nonzero real-coefficient stencil $A(z)=\sum_{i=0}^{k-1}a_i z^i$ satisfies $A(1)=0$ and $\sum_i a_i x_i^2\ge0$ for every length-$k$ modular ordinary linear progression contained in $B$. Then $C(z)^2$ divides $A(z)$ for $C=\operatorname{lcm}_{p\le m}(z^p-1)$. In particular the $1+2\sum_{p\le m}\varphi(p)$ sample length cannot be reduced within this stencil criterion.

For any $p\le m$, choose an open interval of shifts $v$ for which all representatives $v,v+1/p,\ldots,v+(p-1)/p$ are in $B$. For a fixed such shift, the $p$ cyclic starts of the $1/p$-step progression give $p$ nonnegative stencil evaluations whose sum is $A(1)$ times the sum of the squared representatives. Hence all vanish. Differentiate these identities in $v$ to get $\sum_i a_i (v+((i+r)\bmod p)/p)=0$ at every cyclic start $r$. Subtracting the identity at $r$ from that at $r+1$ gives $\sum_{i\equiv p-1-r\bmod p}a_i=0$, since the sum of all $a_i$ vanishes. Thus $z^p-1$ divides $A$.

Now fix a cyclic start and vary the step through $1/p$ by $t$ in both directions, keeping all positions inside the same open representative intervals for sufficiently small $t$. Each evaluation remains nonnegative and attains its minimum zero at $t=0$. Its derivative there gives $\sum_i i a_i(v+((i+r)\bmod p)/p)=0$. Varying $v$ first gives $\sum_i i a_i=0$; subtracting successive cyclic starts then gives $\sum_{i\equiv s\bmod p}i a_i=0$ for every $s$. Thus $z^p-1$ also divides $zA'(z)$. Its roots are nonzero and simple, so all their multiplicities in $A$ are at least two. Applying this to every $p\le m$ proves the claim. This obstruction assumes a fixed linear combination of the quadratic moment; other statistics or reachability criteria are outside its scope.

## From the block to the integer recursion

Write $R_{k,D}(N)$ for the maximum size of a subset of $[1,N]$ with no nonconstant integer-valued length-$k$ polynomial sequence of degree at most $D$. For $k\ge k_0$, the block above gives, for sufficiently large $d$ and $M=\lceil C_{D,k}N^{2/d}\rceil$,
$$ \frac{R_{k,D}(N)}{N}\gg_{D,m,k}\lambda^d d^{-4D-1}\frac{R_{k,2D}(M)}{M}. \tag{*} $$
Here $C_{D,k}$ is any sufficiently large fixed constant. To see this, put $b=d/M$, choose $A\subset[1,M]$ attaining $R_{k,2D}(M)$, and write $Y(x)=\sum_j\{Qx_j\}^2$ on $S$. For $v$ uniform on $[-M-1,M+1]$ retain those $x\in S$ with $Y(x)/b-v\in A+(-h,h)$, where $0<h<2^{-2D-2}$. The intervals associated to $A$ are disjoint, and all lie in the integration range after the translation for every fixed $Y(x)/b\in[0,M]$. Some $v$ therefore leaves a region $S'$ of measure $\gg |S||A|/M$.

Take a nonconstant integer polynomial sequence $f(i)\in[1,N]$, of actual degree $t\le D$, on a torus sample $x_i=u+f(i)\theta$. If all lie in $S'$, their $Q$-multiple representatives $y_i$ are ordinary polynomials of degree at most $t$, so $Y_i=\|y_i\|^2$ has degree at most $2t$. The unique labels $a_i\in A$ differ by less than $h$ from $Y_i/b-v$. If $k>2t+1$, their $(2t+1)$st differences vanish, as these are integers of absolute value at most $2^{2t+1}h<1$. If $k=2t+1$, the $k$ labels already lie on a polynomial of degree at most $2t$ by interpolation. Thus $a_i$ form a degree-$\le 2D$ sequence in $A$ and must all equal one value. Their label intervals imply
$$ \binom{2t}{t}\|\Delta^t y_0\|^2=\Delta^{2t}Y_0\le 2^{2t} h b. $$
Here $q=\Delta^t f(0)$ is a nonzero integer of size at most $2^{t-1}N$, and $qQ\theta\equiv\Delta^t y_0$ in the torus. The projection of a real $d$-ball of radius $C_D\sqrt b$ to the torus has measure at most $(C'_D b/d)^{d/2}$, by the Euclidean ball volume bound. The probability that any of the $O_D(N)$ multiples $qQ\theta$ lie in this projection is less than one for the displayed choice of $M$, since each has Haar-uniform distribution. Choose a direction avoiding all of them. Every shift then gives a polynomial-progression-free set of sampled indices, and some shift has at least $N|S'|$ indices. This proves (*).

In the terminal layer, when $2D\ge k-1$ and $k=2D+1$ is minimal, $R_{k,2D}(M)=1$. The same bound with $1/M$ holds without defining any higher layer by simply retaining one radius label. For the $k=9$ example the three layers have $(D,m)=(1,3),(2,2),(4,1)$. Repeated minimization of $a d+c(2\log N/d)^{1/s}$ sends the energy constant $(c/s)^s$ to $2a(c/s)^s$ at the next stage, with $a=\log(1/\lambda)$. This yields the displayed coefficient $6.65941714837\ldots$.
