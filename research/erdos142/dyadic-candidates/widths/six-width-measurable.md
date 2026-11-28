# Ordering, elimination and exact grid convergence for the signed six-width model

Fix lower heights $0<x<1/2$ and upper offsets $0<t<h$, $0\le h\le1/2$. The six signed widths of CubeJerry take values in $[-1,1]$, satisfy the two upper and one lower arc-length inequalities, the local upper inequalities, and the lower/lower (LL) and lower/upper (LH) midpoint inequalities. The area is one half of the integral of $L+W$ plus one quarter of the integral of $P+U+M+V$. All statements below concern this model and include constraints at zero-length arcs.

## Ordering and eliminating two upper widths

At each upper offset replace $(P,U)$ by $(\min(P,U),\max(P,U))$ and $(M,V)$ by $(\min(M,V),\max(M,V))$. This preserves area pointwise. LL and the strongest local inequalities are invariant, and the source widths $P,M$ in the mixed constraints can only decrease. The smaller new right width is nonnegative when added to the larger left width, since its original paired width is at most the new partner. The same reasoning holds for the smaller left width plus the larger right width. Thus the sort preserves both arc-length inequalities.

Consequently one may impose $P\le U$, $M\le V$. The original LL, LH and local rows then reduce to five:
$$
 L(x)+L(z)+U((x+z)/2)\le1,\quad W(x)+W(z)+V((x+z)/2)\le1,
$$
$$
 P(t)+2W(x)+2V(s)\le1,\qquad M(t)+2L(x)+2U(s)\le1,\qquad P(t)+U(t)+2V(t)\le2,
$$
where $s=1/4+(x+t)/2<h$. For fixed $L,W,U,V$ define
$$
 p(t)=\min\{U(t),2-U(t)-2V(t),\ \mathop{\rm ess\,inf}_{0<x<2h-1/2-t}(1-2W(x)-2V(s))\},
$$
$$
 m(t)=\min\{V(t),\ \mathop{\rm ess\,inf}_{0<x<2h-1/2-t}(1-2L(x)-2U(s))\}.
$$
The infimum over an empty interval is $+\infty$. These are measurable by Fubini applied to the rational sublevel sets. Besides the four signed caps, the lower local constraints and both LL rows, the remaining feasibility checks are
$$
 p\ge\max(-1,-V),\qquad m\ge\max(-1,-U) \quad\text{a.e.}
$$
For these four major widths $P=p,M=m$ maximize the area pointwise. This follows directly from Fubini and the absence of any target occurrence of $P,M$ after ordering. It gives an exact four-function variational formulation.

## Completeness of the common-phase discretization

Let $F_n$ be the maximum of the unrounded common-phase LP over all integer cutoffs $0\le H\le n/2$, at $n=2^d,d\ge2$. Retain only equal-parity LL and LH pairs in this LP. The existing phase argument shows every feasible measurable area is at most $F_n$. Splitting into the two residue classes proves $F_{2n}\le F_n$.

Then the descending limit is exactly the attained measurable maximum. To prove this, take optimizers at $n\to\infty$, and pass to $H/n\to h$. Extend the upper widths by zero for larger offsets. Make all profiles constant on grid cells indexed from zero. They are uniformly bounded, so each of the six coordinates converges along a common subsequence weak-* in $L^\infty(0,1/2)$. This sequential compactness holds because $L^1(0,1/2)$ is separable. The limiting upper profiles vanish a.e. above $h$, and convergence against the constant test function passes the objective exactly. Local inequalities and caps pass against nonnegative tests with compact support in the relevant height interval.

For any fixed LL or LH expanded linear inequality write its continuum endpoints as $x,z$ and its target as $t=d+(x+z)/2$, with $d=0$ or $1/4$. Test the discrete linear inequality at every equal-parity pair $i,j$ with weight $2n^{-2}\phi(i/n,j/n)$, where $\phi\ge0$ is smooth, compactly supported in the open region of valid endpoint pairs in the limiting domains, and extended by zero to the plane. For all large $n$, every contributing row exists because of the support margin. Interchange the two indices in the LL rows where needed, as endpoint heights are interchangeable in those rows.

For a term associated with $x=i/n$, its coefficient after summing over $j\equiv i\pmod2$ is uniformly
$$
 n^{-1}\left(\int \phi(i/n,z)\,dz+O_\phi(1/n)\right).
$$
The same holds for a term associated with $z=j/n$. For a target term let $k=nd+(i+j)/2$. With $k$ fixed, $j=2(k-nd)-i$ has the required parity for every $i$. The coefficient of the target width therefore is uniformly
$$
 n^{-1}\left(2\int\phi(x,2(k/n-d)-x)\,dx+O_\phi(1/n)\right).
$$
These formulas are direct uniform Riemann sums. The factor 2 is the Jacobian of the change from $z$ to $t$ at fixed $x$. The marginal test functions in parentheses are smooth and compactly supported. Summing the errors and replacing evaluations on the grid by cell integrals costs $O_\phi(1/n)$ since all widths are bounded. Weak-* convergence now passes the inequality against every such $\phi$. It follows that all continuum inequalities hold for almost every valid endpoint pair; using Lebesgue representatives upgrades to all tuples of Lebesgue points by averaging over small squares, as in the existing common-phase audit. Hence the limiting profile is feasible in the measurable model and its area equals $\lim F_n$.

For fixed $h$, exactly the same argument works for the two cutoffs adjacent to $nh$. The direct phase upper interpolates their optima, while any limit point of the optimizers for either sequence is feasible at $h$. Consequently the phase-interpolated upper converges to the fixed-cutoff optimum for every real $h$. A maximum over all profiles and arbitrary cutoffs exists in the a.e. sense.

One can choose representatives satisfying all inequalities at every interior height tuple, so the measurable maximum also applies when the rows are read literally pointwise. At every argument replace the widths by their symmetric radius-$1/k$ interval averages (extend arbitrarily beyond the endpoints). For any fixed valid interior tuple, its simultaneous translates by almost every sufficiently small shift have all arguments at Lebesgue points and preserve the affine midpoint relation. Thus for all sufficiently large $k$ these averaged widths satisfy that tuple's row. For every single coordinate and height, take its limit along one fixed free ultrafilter on the positive integers. These limits exist in the compact interval $[-1,1]$. Since the rows are linear and closed, every valid interior tuple satisfies its row for the resulting functions. At each Lebesgue point the ordinary sequence of averages already converges to the given value, so the final functions differ from measurable representatives only on a Lebesgue null set. Their area is unchanged.
