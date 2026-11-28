# The sharp cost of a separate additive crossing detector

Let $L=2/3$, $c_i\in[1/6,1/2]$ and
$I_i=(0,L)\setminus[c_i-\epsilon_i,c_i+\epsilon_i]$, with
$0<\epsilon_i<1/12$. For each coordinate choose a measurable real
$g_i$ on $I_i$, not necessarily the same function or even a convex
function across the removed gap. Assume that every ordinary five-term
progression in $I_i$ satisfies
$$
 g_i(x_0)-2g_i(x_2)+g_i(x_4)\ge0,
$$
with left side at least $2w>0$ whenever the two endpoints are on
opposite sides of $c_i$. For all intervals $J$ of length $w$,
$$
 \left|\left\{x\in\prod_{i=1}^d I_i:\ \sum_i g_i(x_i)\in J\right\}\right|
       \ \le\ C(2/3)^d d^{-3/2}
$$
for an absolute $C$. Ordinary progressions alone suffice for the upper
bound. The hinge construction at the standard seam satisfies the
stronger required positivity on modular progressions and attains
$(2/3)^d d^{-3/2}$ up to a constant.

## A large slope on a fixed subinterval

Fix a coordinate with $\epsilon=\epsilon_i\le1/500$. On each component
of its domain the function is convex: inserting the intervening
quarter-points in any ordinary midpoint triple gives midpoint
convexity, and measurability gives convexity. Put $h=3\epsilon$ and
write $p_k=c+(k+1/2)h$ for $-4\le k\le4$. All nine points are
retained. Define the even-grid secant slopes by
$$ D_j=(g(p_{j+2})-g(p_j))/(2h),\qquad j=-4,-2,0,2.$$
The three ordinary five-term progressions starting at $p_{-4},p_{-2},p_0$
give $D_{-4}\le D_{-2}\le D_0\le D_2$ and
$D_0-D_{-2}\ge w/h$. Therefore either $D_{-4}\le-w/(2h)$ or
$D_2\ge w/(2h)$. The first and last secants lie entirely in the
respective left and right components, leaving the two intervals
$$
 (c-1/8,c-3/32),\qquad (c+3/32,c+1/8)
$$
strictly farther out. Convexity propagates the relevant secant bound
to every secant in at least one of these two fixed-length intervals.
There $g$ is strictly monotone and its inverse is Lipschitz with
constant $2h/w$. Conditional on a uniform coordinate lying in this
interval, the density of $g(x)$ is consequently bounded by
$64h/w=192\epsilon/w$.

## Concentration after independent conditioning

Write $\bar\epsilon=d^{-1}\sum_i\epsilon_i$. If
$\bar\epsilon>1/1000$, the volume estimate
$$
 \prod_i(2/3-2\epsilon_i)
 \le (2/3)^d e^{-3d\bar\epsilon}
$$
is already stronger than the claim for large $d$. Otherwise at least
half the coordinates have $\epsilon_i\le2\bar\epsilon\le1/500$.
Independently mark each such coordinate when it lies in the favourable
interval from the previous part. Its marking probability is at least
$3/64$. Except on a set of product probability $e^{-c d}$, at least
$c d$ coordinates are marked. Conditional on the marking pattern their
values are still independent.

For $k$ independent real random variables with densities bounded
by $D$, the density of their sum is at most $\sqrt{e/k}\,D$. For $k>1$
apply the sharp Young convolution inequality with all input exponents
$p=k/(k-1)$ and output exponent $\infty$. Each input has
$\|f_i\|_p\le D^{1/k}$, and the sharp Young constant is
$[(k/(k-1))^{k-1}/k]^{1/2}$. Convolution with the remaining independent
probability measures cannot increase this bound. [Beckner's paper](https://annals.math.princeton.edu/1975/102-1/p11)

Applying this to the marked coordinates shows that any interval of
length $w$ has product probability at most
$C\bar\epsilon/\sqrt d+e^{-c d}$. Multiply by the preceding bound
on the domain volume and use
$\sup_{u\ge0}u e^{-3du}=1/(3ed)$. This proves the asserted upper bound,
including for dimension-dependent, nonidentical choices of the gates.

The result concerns an additive detector whose *individual*
nonnegative even differences enforce the absence of crossings by
membership in one bin. It does not constrain a joint non-additive
statistic, multiple accepted bins with a separate arithmetic rule, or
the actual five-term extremal function.
