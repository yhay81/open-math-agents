# A direct nine-term calculation

Let $R_D(N)$ denote the greatest size of a subset of $[N]$ containing no nonconstant nine-term polynomial sequence of degree at most $D$. Integer values may repeat. Consecutive integer labels interpolate in the integer-valued binomial basis even when their monomial coefficients are rational. In particular $R_1=r_9$. All logarithms below are natural. [O'Bryant's definitions and three-layer construction](https://arxiv.org/html/0811.3057)

The three coordinate widths $3/4,3/10,1/16$ yield

$$r_9(N)\gg N(\log N)^{-13/8}\exp\{-4(8\log(4/3)\log(10/3)\log16)^{1/4}(\log N)^{1/4}\}.$$

The numerical coefficient is $6.659417148372222\ldots$. The proof below uses only nine sample times in each layer.

## Linear input

Let $x_i\in(0,3/4)$, $0\le i\le8$, be the coordinate representatives of a linear torus sequence with step $\theta$. Among $0,\theta,2\theta,3\theta$ some two have circular distance at most $1/4$ by averaging their four circular gaps. Choose $p\in\{1,2,3\}$ with $\|p\theta\|\le1/4$ and let $s$ be its centered representative. Then $x_{a+p}-x_a=s$ for every available $a$, since all other representatives have magnitude at least $3/4$.

Put $C(z)=z^4+z^3-z-1$ and $R_p(z)=C(z)/(z^p-1)$. The three quotients are $(z+1)(z^2+z+1),z^2+z+1,z+1$. Each has positive integer coefficients and full support in its degree range. If $E$ shifts the time index, then $C(E)^2=R_p(E)^2\Delta_p^2$ and the coefficients of $C^2$ in increasing degree are $(1,2,1,-2,-4,-2,1,2,1)$. As a check on the quadratic-moment proof, $C(E)^2x_0^2=2(6s/p)^2$ even when different coordinates use different strides.

For the stated polynomial factor use $f(x)=\sum_{\ell=1}^4(x-\ell/6)_+$ instead. Trim the $1/d$-neighborhood of its four breakpoints. On every stride triple, $\Delta_p^2 f\ge0$. If its endpoints straddle a breakpoint, the corresponding hinge contributes the distance of the nearer endpoint to that breakpoint, at least $1/d$. In the $d$-fold product set $F=\sum_j f(x_j)$. Under normalized measure on the trimmed coordinate set the $d$ summands are independent and bounded. Chebyshev places at least half the mass in an interval of length $O(\sqrt d)$. Select a bin of width $1/(16d)$ there. The resulting region has measure $\gg(3/4)^d d^{-3/2}$ because the trims cost $O(1/d)$ per coordinate. For a sampled progression in this region $C(E)^2 F(0)\le1/(2d)$ by the positive coefficient sum of eight. Every coordinate and every available stride triple contributes nonnegatively with integer weight at least one. No stride triple crosses a breakpoint. Every stride edge belongs to a stride triple since $9\ge3p$.

The two endpoints of every stride edge thus have sixth multiples in the same unit cell before reduction. With $y_i=\{6x_i\}$ this gives $y_{a+p}-y_a=6s$. Since $s'=6s/p\equiv6\theta\pmod1$, every intermediate $y_{a+t}$ equals $y_a+ts'$ for $0\le t\le p$ by real interpolation between the endpoints in $[0,1)$. These overlapping windows cover all adjacent pairs. The projected vector progression is therefore real-linear with the same torus endomorphism, coordinatewise multiplication by six, for every coordinate.

## Quadratic input

Let $x_i\in(0,3/10)$ represent a torus polynomial of degree at most two and let $\alpha=\Delta^2x_i\pmod1$. Choose $p=1$ when $\|\alpha\|\le2/5$. Otherwise $\|4\alpha\|\le2/5$, so choose $p=2$. All available $\Delta_p^2x_a$ agree with the centered representative of $p^2\alpha$ because their magnitudes are strictly below $3/5$. Consequently $x_0,x_2,x_4,x_6,x_8$ form an ordinary quadratic in every coordinate. This also holds for the choice $p=1$ by restriction to even indices. In vector form write these five points as $P(l)=u+v(l-2)+c(l-2)^2$ for $l=0,\ldots,4$.

Trim $x$ with $\operatorname{dist}(8x,\mathbb Z)\le1/d$ at cost at most $2/d$ in each coordinate. Set $H=\sum x_j^2$ and select one bin of width $w=c_0 d^{-5}$ from a Chebyshev concentration interval of length $O(\sqrt d)$. Its measure is $\gg(3/10)^d d^{-11/2}$ for fixed small $c_0>0$. If all samples lie in this bin, $H_l=\|P(l)\|^2$ satisfies

$$24\|c\|^2=\Delta^4H_0\le8w,\qquad \tfrac18(H_0+H_4-2H_2)=\|v\|^2+2\langle u,c\rangle+4\|c\|^2.$$

Since $\|u\|\le\sqrt d$, it follows that $\|v\|^2\le w/4+2\sqrt{dw/3}$. Both $P(1)-P(0)$ and $\Delta^2P(0)$ thus have norm at most a fixed multiple of $c_0^{1/4}/d$ for large $d$. For every $0\le i\le8$, interpolation of any real lift of the original binomial polynomial gives the torus congruence

$$8(x_i-x_0)\equiv4i(P(1)-P(0))+i(i-2)\Delta^2P(0).$$

Take $c_0$ small enough that the right side has norm below $1/(2d)$ at all nine times. The seam trim at $8x_0$ guarantees that the displayed expression is the actual difference of the chosen representatives of $8x_i$ and $8x_0$. It is real-quadratic in $i$. For actual input degree $t<2$, the $(t+1)$st finite differences are integers by congruence and have coordinate magnitudes below $2^{t+1}/d<1$ for large $d$. Thus the projected degree is at most $t$ in the degenerate case too.

## Quartic input and the common recursion

On $(0,1/16)^d$ every input of actual degree $t\le4$ already has real degree at most $t$. Each $(t+1)$st difference is integral with magnitude strictly below $2^t/16\le1$, coordinate by coordinate. For $t=4$ the nine-term sequence has all four requisite fifth differences. Use the projection multipliers $Q=6,8,1$ in the successive layers.

At a layer with $D=1$ or $2$, take $M=\lceil C N^{2/d}\rceil$, $b=d/M$, and $A\subset[M]$ of size $R_{2D}(M)$. For a real projected point $y$, $Y=\|y\|^2\in[0,d]$. Retain points whose $Y/b$ is within $h=2^{-11}$ of $a+v$ for some $a\in A$. Averaging $v$ on $[-M-1,M+1]$ retains a fraction at least $h|A|/(M+1)$ of the chosen block. The admissible $v$ intervals are disjoint and entirely inside that averaging range. For the terminal layer $D=4$, Chebyshev concentrates $Y$ in width $O(\sqrt d)$ under the box measure. Choose one shell of width $hb$ retaining a fraction $\gg\sqrt d/M$ when $M\gg\sqrt d$. This condition holds for the dimensions chosen below.

If all $u+f(i)\theta$ belong to a retained region for a nonconstant integer progression of actual degree $t\le D$, its projected vectors $y_i$ have real degree at most $t$. Their squared norms have degree at most $2t$. When labels are used, all their $(2t+1)$st differences vanish since they are integers and their rounding errors are bounded by $2^{2t+1}h<1$. Their values form a polynomial progression of degree at most $2D$, so all labels must coincide, including when some values repeat. In the terminal layer the same single-shell conclusion already holds. In each case,

$$\binom{2t}{t}\|\Delta^t y_0\|^2=\Delta^{2t}Y_0\le 2^{2t}hb.$$

The equality includes the case in which the projection loses degree, making both sides zero. The left side is also the squared norm of a representative of $Qq\theta$ times the binomial constant, where $q=\Delta^t f(0)$ is a nonzero integer with $|q|\le2^{t-1}N$. The projected Euclidean ball of radius $C'\sqrt b$ has Haar measure at most $(C''b/d)^{d/2}$ by the Euclidean ball volume formula. Every nonzero-integer multiple $Qq\theta$ is Haar-uniform for uniform $\theta$. Taking $C$ large and a union bound over the at most $16N$ nonzero possible integers $q$ makes the union probability smaller than one. Some slope avoids every forbidden image. Averaging its origin then yields at least $N$ times the retained measure in integer sample indices.

Set $(a_1,a_2,a_4)=(\log(4/3),\log(10/3),\log16)$. Up to an additive $O(1)$, the exponential cost of three iterations with dimensions $d_1,d_2,d_4$ is $\sum a_i d_i+8\log N/(d_1d_2d_4)$. Choose each $d_i$ to be an integer nearest to $(8a_1a_2a_4\log N)^{1/4}/a_i$. Rounding the dimensions and the three values of $M$ changes the cost by $O(1)$. The polynomial prefactor is $d_1^{-3/2}d_2^{-11/2}d_4^{1/2}\asymp(\log N)^{-13/8}$. This proves the stated lower bound for the ordinary extremal number. The corresponding upper profile remains open.
