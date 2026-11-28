# A cap-set obstruction for rectifying five-term torus progressions

Let $T=\mathbb R^d/\mathbb Z^d$ have normalized Haar measure $\mu$, with quotient map $\pi$. For a Haar-measurable $B\subset T$, fix one lift $L:B\to\mathbb R^d$ satisfying $\pi L(x)=x$. Call a progression proper if its five terms are pairwise distinct. Write $c_d$ for the largest size of a set in $\mathbb F_3^d$ containing no affine line.

**Proposition.** Suppose that outside a Haar-null set of parameter pairs $(a,h)\in T^2$, every proper progression $a,a+h,\ldots,a+4h$ in $B$ satisfies

$$L(a)+L(a+4h)=2L(a+2h).$$

Then $\mu(B)\le c_d/3^d$. In fact the set $B^*$ of density-one points of $B$ meets every coset of $T[3]=\{x:3x=0\}$ in a cap. If the midpoint identity holds pointwise even for progressions with repetitions, then $B$ itself meets every such coset in a cap. Under the proper-only hypothesis the pointwise statement for $B$ can fail. A single three-point affine line in $T[3]$ contains no proper five-term progression. The lift in the proposition can be arbitrary provided the stated exceptional set is contained in a measurable null set.

**Proof.** Suppose that $x,x+\gamma,x+2\gamma$ are density-one points, where $\gamma$ has order three. Write $r,s,g$ for elements of $\mathbb F_3$. We may choose $a$ near $x$ and $\eta$ near zero so that the fifteen points

$$X_{r,t}=a+r\gamma+t\eta\qquad(r\in\mathbb F_3,\quad 0\le t\le4)$$

are pairwise distinct and lie in $B$. Indeed, take $a-x$ and $\eta$ independently uniform on the centered cube $Q_\delta$ of radius $\delta$. Conditional on $\eta$, each point is uniform on a translate of $Q_\delta$ inside $x+r\gamma+Q_{5\delta}$. Its chance of missing $B$ is at most $\mu((x+r\gamma+Q_{5\delta})\setminus B)/\mu(Q_\delta)=o(1)$. A finite union bound gives the claim. Collisions would require $(t-t')\eta=(r'-r)\gamma$ for $t\ne t'$, which excludes only finitely many $\eta$. For each $s,g$ the map $(a,\eta)\mapsto(a+(s+g)\gamma,\eta+g\gamma)$ is a translation of $T^2$. The nine exceptional inverse images together still have measure zero.

Consider the progression starting at $X_{s+g,0}$ with step $\eta+g\gamma$. Its middle and terminal points are $X_{s,2}$ and $X_{s-g,4}$. For each $s$, summing the three midpoint identities over $g$ gives

$$6L(X_{s,2})=\sum_r L(X_{r,0})+\sum_r L(X_{r,4}).$$

The right-hand side is independent of $s$. The lifts of three distinct middle points would therefore agree, a contradiction. This proves the density-point assertion. In the pointwise case allowing repetitions the same sum works with $a=x$, $\eta=0$ whenever the three points of the original line belong to $B$. Finally, Lebesgue differentiation gives $\mu(B^*)=\mu(B)$. Integrating $\sum_{h\in T[3]} 1_{B^*}(x+h)\le c_d$ over $x$ proves the measure bound. For a measurable lift, exceeding the bound thus forces a positive-measure set of proper parameter pairs violating the midpoint identity.

**Sharpness in dimensions one and two.** For $B=[0,2/3)^d$, use its coordinate representatives. In one coordinate let $\theta\in[-1/2,1/2]$ represent the step. Whenever $|\theta|\le1/3$, consecutive real differences must equal $\theta$, since any other representative has magnitude at least $2/3$, while the interval has diameter strictly below $2/3$ between any two selected points. When $|\theta|>1/3$, the centered representative of $2\theta$ has magnitude strictly below $1/3$, and the same reasoning applies to the two successive differences of the even terms. The coordinatewise lift therefore obeys the identity for every five-term progression. In one dimension $c_1=2$. In two dimensions a cap of size five would have line occupancies $(2,2,1)$ in each of the four directions. This accounts for only eight pairs, although five points have ten. The four points of $\{0,1\}^2$ give equality. Thus the exact largest measures are $2/3$ and $4/9$ for the two dimensions, even with the almost-everywhere hypothesis.

**Dimension three.** The graph $z=x^2+y^2$ is a nine-point ternary cap. Along any nonzero horizontal direction $v$ the quadratic coefficient $v_1^2+v_2^2$ is nonzero in $\mathbb F_3$, while vertical lines meet the graph once. For the upper bound, ten cap points would have occupancies $(4,4,2)$ or $(4,3,3)$ in each of the thirteen directions of parallel planes. Within a direction there are at most thirteen pairs sharing a plane. Each pair determines a line contained in four plane directions. This gives $4\binom{10}2=180>13^2$ pairs with a marked direction, a contradiction. The torus maximum consequently lies between $8/27$ and $1/3$ as a supremum. Attaining $1/3$ would require a compatible lift and carries additional conditions beyond the finite cap calculation. Davis and Maclagan give both the small cap values and the plane count in Propositions 1–3. [Full proof of the finite cap values](https://fougeron.perso.math.cnrs.fr/materiel/PP2/17%20set.pdf)
