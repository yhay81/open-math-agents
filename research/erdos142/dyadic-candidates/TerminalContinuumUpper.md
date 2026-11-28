# A finite global upper bound for the oriented terminal width model

Keep $e=3/52$ and the height ranges and branch centers from the nonlinear profile. The model in this note imposes the two following sufficient angle guards. For $-1/3\le z\le x\le1$ and $a=3x+z-3y$, $d=x+3z-3y$ with $0\le y\le4/3$, $0\le a,d\le4$, require
$$
 3L(x)+L(z)\le g(a)+3g(y),\qquad
 2L(x)+2L(z)\le1/4+g(a)+g(d).
$$
The lower shrinkage satisfies $0\le g\le1/8$ on $(0,4)$. At each upper offset the model can choose a single arc with $0\le L\le1/8$ and total angle width $S=2L$, or the two previously certified arcs with $0\le L\le1/10$ and $S=\min(4L,4L/3+1/12)$. Allow arbitrary measurable choices, including choices with any number of switches. The area is
$$P=1/16+(3/52)\left(\int_{-1/3}^1 S(u)\,du-2\int_0^4g(v)\,dv-1/12\right).$$
Then every such profile satisfies
$$
 P\le\frac{172393981161}{2662400000000}=0.06475134508751502\ldots .
$$
The exact rational feasible profile $P=5744171/88800000$ reaches $0.06468661036036036\ldots$. In particular the gap is below $0.000065$ in absolute area, about one thousandth of the feasible area. The corresponding leading coefficient for a construction in this model is at least $4.996520359558164\ldots$, compared with the currently attained $4.997128904369332\ldots$. This bounds the area of profiles satisfying the displayed guards. A different height obstruction or a different valid choice of lifts can produce different feasible inequalities.

The pointwise polygon used below also covers two arbitrary asymmetric arcs around these centers with the same designated lifts. If all physical displacements at a height have magnitude at most $L$, their common span is at most $2L$. The [sharp angular capacity theorem](FixedProjectionAngularOptimum.md) gives $S\le\min(4L,4L/3+1/12)$ even for this larger local class. Thus the arbitrary-switch certificate above applies when the two displayed height guards are retained. The one-cutoff packet below uses the additional cap $L\le1/10$ in its two-arc region and concerns the original width modes.

## Common grid phases for measurable widths

Both angular modes satisfy the convex local relaxation $0\le L\le1/8$ and
$$0\le S\le\min(4L,4L/3+1/12).$$
For the single arc the second upper bound follows from $L\le1/8$. Put $n=192$. For integer indices $-n/3\le j\le i<n$ and $0\le k<4n/3$ let $a_0=3i+j-3k$ and $d_0=i+3j-3k$; retain only triples with $0\le a_0,d_0<4n$. At every phase $t\in(0,1)$ the five heights
$$x=(i+t)/n,\quad z=(j+t)/n,\quad y=(k+t)/n,\quad a=(a_0+t)/n,\quad d=(d_0+t)/n$$
obey exactly the two defining linear height identities. Thus the guard rows apply to these five evaluations. Integrating each evaluation over $t$ gives the same inequalities on the corresponding individual cell averages. The local inequalities and the area also commute with taking cell averages.

If the model only imposes the guard rows for almost every triple, use Lebesgue representatives. For almost every phase all finitely many sample heights are Lebesgue points of the respective one-dimensional functions. Average each guard over small balls about the sample triple intersected with the oriented domain, taking half-balls if $x=z$. The domain's other boundaries are strict at every sampled positive phase. Each nonzero height form has a marginal density bounded by $O(1/r)$ on an interval of length $O(r)$, so all these averages converge to the sampled representatives. This also establishes the cell-average rows for the almost-everywhere convention.

## Integer dual check

The JSON [terminal-upper-192.json](terminal-upper-192.json) lists 439 nonnegative rational row weights in units $10^{-8}$. A record gives row type, indices $(i,j,k)$, and the weight numerator. Subtract the weighted rows from the unnormalized objective $\sum S_i-2\sum g_j$. If $m$ is the total weight of mixed rows and $\alpha_i,\beta_j$ are the remaining coefficients of $L_i,g_j$, the resulting upper bound is
$$
 m/4+\tfrac18\sum_j(\beta_j)_+
 +\sum_i \max\{0,\;1/8+\alpha_i/32,\;1/4+\alpha_i/8\}.
$$
The three terms in the maximum are the values of $S+\alpha_iL$ at the three upper corners of the local polygon. Dividing by $n$ and restoring the area constants gives the announced rational. The checker needs only Python's standard library:

    python3 check_terminal_upper.py terminal-upper-192.json

The generator uses an LP solver to select multipliers. Neither its numerical objective nor its optimality is assumed by the certificate.

For the one-cutoff family a sharper packet, [terminal-threshold-upper.json](terminal-threshold-upper.json), contains eleven duals on grids of size 96 or 192. Their closed cutoff intervals cover the entire allowed range. In each band, cells entirely below that band use the sharper one-arc local support, and cells starting above its upper endpoint use the two-arc local support. The same verifier checks this coverage and all the rational area bounds. The result is
$$P\le\frac{10339950760361}{159744000000000}
=0.06472825746419897\ldots .$$
The gap from the exact 24-grid construction is below $0.000042$, and the leading coefficient is at least $4.996737344081463\ldots$ in this one-cutoff model.

## Can lower and upper hierarchies converge to the same value?

For the model restricted to **one cutoff** separating the one-arc initial interval from the two-arc tail, they can. At resolution $n$ allow a free cutoff cell. In earlier cells use the one-arc polytope $0\le S\le2L$, $0\le L\le1/8$; in later cells use the two-arc polytope $0\le S\le\min(4L,4L/3+1/12)$, $0\le L\le1/10$. Use the preceding convex relaxation only in the cutoff cell, impose all the common-phase rows, and maximize over the choice of cutoff cell. An endpoint cutoff can be included. The resulting finite optimal values converge to the supremum of the measurable one-cutoff guard model.

Here are details of the converse to the common-phase upper bound. From discrete optimizers at any resolutions tending to infinity, choose a subsequence along which the cutoffs converge and the bounded profiles, extended as step functions, converge weak-star in $L^\infty$. Away from the limiting cutoff their pointwise linear box inequalities pass to the weak-star limit. To pass a guard, weight all its lattice rows by a nonnegative smooth test function compactly supported in the interior of the height domain, divided by $n^3$, and add. For a term $g_{3i+j-3k}$, change lattice coordinates from $(i,j,k)$ to $(i,3i+j-3k,k)$. This is an integer bijection with determinant one. For $g_{i+3j-3k}$ change instead to $(i+3j-3k,j,k)$. The inner two-dimensional Riemann sums of each test then converge uniformly in the remaining height coordinate to its continuous marginal. The original coordinate terms are immediate. Boundedness and weak-star convergence now pass both integrated guards to the limit. Testing over the interiors suffices for the almost-everywhere model. Total area passes against constant tests. Any limiting slack in the local upper width $S$ can be removed by taking the available full angle width, which does not occur in either guard.

Piecewise affine lower constructions are dense in objective as well. Start with any feasible one-cutoff profile. First remove its upper angular width on a strip of radius $\eta$ about the cutoff by setting $L=0$ there, losing $O(\eta)$ in area. For small $\epsilon>0$, average $g$ and $L$ along common affine maps $v\mapsto(1-\epsilon)v+\epsilon/2+t$ for $|t|<\epsilon/4$, choosing $\epsilon\ll\eta$. These maps send both height ranges strictly inside themselves and preserve $a=3x+z-3y$, $d=x+3z-3y$, and $x\ge z$. Hence the smoothed profiles satisfy the guards. Their $L^1$ distance from the original trimmed functions tends to zero, by strong continuity of small affine changes of variables on integrable functions. Each profile is now Lipschitz by translation of the averaging interval. The zero strip prevents two local modes from mixing, and remains wide enough to move the cutoff to a grid point. Interpolate on a fine grid. A uniform upper interpolation error for $g$ can be added and capped at $1/8$ to put it above the smoothed $g$. Subtract the corresponding error for $L$ and take its positive part to put it below the smoothed $L$. Equivalently, apply these one-sided corrections to knot values before interpolation and insert any additional crossing knots of the clamps. Monotonicity in these corrections preserves the guards. Rational one-sided corrections of arbitrarily small size suffice. The loss of area tends to zero by the Lipschitz continuity of both mode width functions. It follows that verified inner profiles and the finite outer threshold problems can approach the same model optimum. This does not identify a closed form for that value.
