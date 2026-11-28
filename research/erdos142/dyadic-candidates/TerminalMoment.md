# A volume obstruction for a single terminal shell statistic

Let D be a positive integer, let U be an open convex subset of the unit cube in d real dimensions, and let Φ be a continuous real function on U. Suppose every length-(2D+1) torus polynomial progression of degree at most D whose representatives lie in U satisfies

    Δ^(2D) [i ↦ Φ(xᵢ)](0) ≥ 0.

Here the finite difference is applied to the scalar sequence (Φ(xᵢ)). Pairwise distinct samples suffice. The same conclusion follows from the sign condition almost everywhere in the torus polynomial coefficients, since failure at an interior sample is open in those coefficients. Then Φ is convex on U. If it is strictly convex, the volume of U is at most 2^(−Dd). This bound is attained by the ordinary square norm on the open cube of side 2^(−D). On a rectangular box Φ is independent of each coordinate whose side length is strictly greater than 2^(−D). Thus in a one-dimensional interval longer than 1/4 a continuous scalar statistic with an everywhere nonnegative fourth difference along five-term quadratic progressions is constant. The assertion allows mixed-coordinate statistics and places no requirements on choosing real polynomial lifts.

## Convexity and finite-order translations

On a relatively compact subdomain, smooth Φ by convolution with a nonnegative mollifier supported in a sufficiently small ball. Its finite-difference inequality persists when a sample and all its translations over the convolution support lie in U. At an interior point x, take the ordinary degree-D progression xᵢ=x+t iᴰw in any real direction w. Apply the inequality to the smooth function and let t tend to zero. The constant and linear Taylor terms disappear since the (2D)th difference annihilates polynomials of degree less than 2D. The coefficient of t² is (2D)!/2 times the second directional derivative, using Δ^(2D) i^(2D)=(2D)!. The Hessian of each mollification is positive semidefinite on the smaller convex domains. On every compact segment inside U the mollifications converge uniformly to Φ. This proves convexity.

Put h=2^(−D). If x,x+v lie in U with v in hℤᵈ, then the sequence alternating between the two locations is a torus polynomial of degree at most D. Its (D+1)st finite differences are ±2ᴰv=0 in the torus. Its (2D)th scalar difference is 2^(2D−1)(Φ(x)−Φ(x+v)). Both choices of starting point are allowed, giving equality of the two values. If distinct samples are required, add i times a small real vector to the progression. All points stay inside U for sufficiently small perturbations, almost every perturbation makes them distinct, and continuity gives the same inequalities in the limit.

For nonzero v, openness allows x to vary a little along its line in direction v with the translated pair still in U. The restriction g to that line is convex and g(s)=g(s+1) for s in a small open interval, parametrizing the segment from x to x+v by [0,1]. Pick two nearby s<t there with t<s+1. The secant slopes on [s,t] and [s+1,t+1] are equal. For a convex function these equal outer slopes force affinity on [s,t+1], and equality one unit apart makes the slope zero. This contradicts strict convexity. In the rectangular case apply this argument to every line parallel to a long coordinate, with v=h in that coordinate. On the line the intervals of constancy cover the entire open coordinate interval.

In the strict case at most one point of each coset of (hℤ/ℤ)ᵈ lies in U. Integration over cosets gives the volume bound hᵈ. Sharpness follows since on the open h-cube all (D+1)st coordinate differences are integers of magnitude strictly less than 2ᴰ h=1. Thus its sampled vectors are ordinary polynomials and Δ^(2D) of the squared norm is the nonnegative central binomial coefficient times the squared norm of the Dth difference.

## An explicit stability estimate for five quadratic samples

Set D=2, h=1/4. On an interval of length h<L≤2h, suppose instead that every admissible five-sample fourth difference is at least −ε. Then

    sup Φ − inf Φ ≤ 3 L ε/(L−h).

In particular, if the oscillation is one, violations of the exact sign condition cannot all have magnitude smaller than (L−h)/(3L). Work first on any closed subinterval [a,b] of length l with h<l≤2h. Write E=ε/2 and e=ε/8. The quadratic samples x+(y−x)(i−2)²/4 for i=0,…,4 yield

    Φ((3x+y)/4) ≤ (3Φ(x)+Φ(y))/4 + e.

This gives the ordinary chord upper bound with additive error E on every subinterval. Indeed, subtract its affine chord, and let M≥0 be the largest excess there. Each interior point is a convex combination with weight 1/4 on one endpoint and 3/4 on a point of the subinterval. The inequality (using the reversed endpoints if needed) now gives M≤3M/4+e. The alternating samples yield |Φ(x+h)−Φ(x)|≤e whenever both locations are in the interval.

Let t=l−h. Using the chord upper bound at a+t and b−t, and the two alternating-pair estimates there, gives |Φ(a)−Φ(b)|≤(l/h)(E+e)≤2(E+e). For example Φ(b)−e≤Φ(a+t)≤(h/l)Φ(a)+(t/l)Φ(b)+E. The other inequality follows by reversal. If z≥a+t, use the chord on [a,z] evaluated at a+t. Since Φ(a+t)≥Φ(b)−e≥Φ(a)−2(E+e)−e, this gives Φ(z)≥Φ(a)−3(l/t)(E+e). For z≤b−t, the reversed argument gives the same lower bound relative to Φ(b). The two ranges cover [a,b] as t≤h. The upper bound throughout is at most max(Φ(a),Φ(b))+E. Consequently the oscillation is at most 2(E+e)+E+3(l/t)(E+e)≤3(l/t)ε, using l/t≥2. Exhausting the open interval by closed subintervals proves the estimate.

The two fourth-difference identities and the passage from quarter points to the full chord error on a compact interval were checked with Lean 4.33.1, with warnings treated as errors. [Formalized inequalities](TerminalFive.lean)

The statement concerns a single sign condition holding throughout an open convex domain. The [five-term construction](FiveTermInterval.md) first selects a thin subset using a second statistic; its hypotheses differ. A separate [exact-lift obstruction](LiftBarrier.md) treats arbitrary measurable supports and specified polynomial output degrees.

## Disconnected masks of complete cells

For q in {8,12,16,20} the same sharp maximum area 1/4 holds for a union of complete open cells of the q-grid on the circle, with a continuous strictly convex statistic on each retained cell. In particular the bound here allows the retained cells to be disconnected and their statistic to be defined separately. A consecutive open interval of length 1/4 is feasible; deleting its internal grid boundaries gives the same measure.

If more than q/4 cells were allowed, one could choose any q/4+1 of them. All 56, 495, 4,368 and 38,760 choices respectively were checked. Translation and reflection reduce them to 5, 29, 147 and 1,032 orbits. Sample eight interior points per cell, at coordinates (v+1/2)/(8q) for the appropriate integer indices v. An exact certificate for each orbit adds nonnegative rational multiples of fourth differences on valid modular quadratic trajectories. Every function value cancels, so the sum is zero. At least one positive summand has index shape (a,b,c,b,a) in one cell with distinct endpoints and 4b=a+3c in ordinary integers. Its fourth difference is 2Φ(a)+6Φ(c)−8Φ(b)>0 by strict convexity. All other summands must be nonnegative. This contradiction excludes that orbit. Repeated samples are legitimate by the continuity perturbation argument above.

The certificate replay checks both third differences modulo 8q, the positive integer numerator and denominator of every multiplier, the strict real quarter-point sample, and every cancellation by rational arithmetic. It does not call the numerical solver. It covers complete cells on the four specified grids; other subdivisions or masks cutting through the cells may have different behavior. [Verifier and certificate archive](terminal-grid/README.md)
