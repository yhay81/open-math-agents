# All maximizers of the signed six-width area

Assume the original, interval-supported measurable six-width model. The [global area theorem](six-width-global-optimum.md) gives the unique maximizing cutoff $h=(6+2\sqrt2)/21$ and the maximum $E_*=(17-6\sqrt2)/28$. The width functions themselves have a scalar freedom and two independent regions of measurable freedom. All formulas below are up to null sets. Put
$$
 c=h/2,\quad v=1-2h,\quad m=5h-2,\quad
 r=\frac1{h+m/2},\quad p=(1-h)r,\quad q=hr,\quad w=rm/2 .
$$

Choose any $a\in[0,w+qv]$, and put $b=w-a$. For $0<x<h$ the lower widths must be
$$ L(x)=a+px,\qquad W(x)=b+qx. $$
For $h<x<1/2$ choose any measurable $0\le\delta(x)\le r(x-h)$ and use
$$ L(x)=a+px-\delta(x),\qquad W(x)=1-a-px+\delta(x). $$
For upper offsets define
$$
 U_1=1-2a-2pt,\quad P_0=2b+q-1+2qt,\quad
 V_1=1-2b-2qt,\quad M_0=2a+p-1+2pt,\quad
 V_0=(2-U_1-P_0)/2.
$$
The upper widths are
$$
\begin{array}{c|cccc}
 t & U & P & V & M\\ \hline
 (0,m) & U_1&P_0&V_0&M_0\\
 (m,v) & U_1-u&P_0-z&V_0+(u+z)/2&V_0+(u+z)/2\\
 (v,c) & U_1&P_0&V_1&V_1\\
 (c,h) & U_1&U_1&V_1&V_1 .
\end{array}
$$
Here $u,z$ are arbitrary measurable nonnegative functions on $(m,v)$ such that
$$
 u(t)+z(t)\le 2\min\{r(t-m),\,r(v-t),\,1-V_0(t)\}.
$$
These inequalities completely describe the optimal face. All maximizers already satisfy $P\le U$ and $M\le V$ before sorting.

## Step 1. Affineness from the dual couplings

In the fixed-cutoff certificate each nonnegative defect has zero integral for a maximizer. Consequently the corresponding inequalities are equalities almost surely for each of that certificate's atoms of positive mass. For the residual $L$ coupling define $F(x)=L(x)$ on lower heights and $F(1/2+z)=(1+M(z))/2$ on upper heights, and put $G(s)=1-U(s/2)$. Then the equality becomes
$$ F(X)+F(Y)=G(X+Y). $$
For the $W$ coupling use $W$, $(1+P)/2$ and $1-V(s/2)$ in the same definitions.

If an atom's interval lengths satisfy strict triangle inequalities, the spherical construction has linearly independent endpoint vectors. The joint law of $(X,Y)$ has strictly positive density on an open ellipse, with projections onto its two endpoint intervals and sum interval. On each rectangle inside the ellipse the measurable Pexider equation forces the functions to be affine with a common slope on the projected intervals. One proof takes the mixed distributional derivative in the endpoints, which gives $G''(x+y)=0$ there. Testing near each point of the sum interval yields $G''=0$ on the sum interval; the affine forms for $F$ follow from the original equation and Fubini. Cover the connected ellipse by overlapping rectangles. Overlaps of endpoint or sum intervals then propagate a common slope between atoms.

For a triangle equality the joint law is on a line. Parameterize by $s\in(0,1)$ with $X=a+(b-a)s$ and $Y=c'+(d-c')s$ or $Y=d-(d-c')s$ as the triangle equality requires. The sum also has a nonzero slope. If two of $F(X),F(Y),G(X+Y)$ are known affine with the same physical-coordinate slope on a common parameter subinterval, subtracting gives this same slope for the third function. Overlaps merge the resulting intervals.

The exact check in six_width_rigidity.py uses the interval atoms from the fixed-cutoff certificate. The 7 strict $L$ atoms and the 9 strict $W$ atoms each form a single connected group by strict overlaps. One round of the line propagation gives these open intervals:
$$
\begin{array}{c|l|l}
 & F \text{ endpoint intervals} & G \text{ sum interval}\\ \hline
 L &(0,v),(c,h),(1/2,1/2+m)&(h,2h)\\
 W &(0,h),(1/2,1/2+m),(1/2+v,1/2+c)&(2v,2h).
\end{array}
$$
Within each row the three endpoint intercepts agree. Label the intervals $1,2,3$ in the displayed order. The positive atoms use pairs $12,13,22,23$ for $L$ and $11,12,13$ for $W$. Since all give the same sum intercept, these pair identities force all three endpoint intercepts equal; the sum intercept is twice that value. Denote the slopes and intercepts by $p,a$ and $q,b$, for now unknown.

To fill the missing lower $L$ interval $(v,c)$, the LL inequality with $y\in(c,h)$ and $x+y\in(h,2h)$ gives $L(x)\le a+px$. Such $y$ exist for every $0<x<h$ because $2c=h$. The diagonal part of the $L$ certificate forces $2L(x)+U(x)=1$ for a.e. $x\in(v,c)$. Take symmetric endpoints about $x$, one in $(0,v)$ and the other in $(c,h)$; these choices have positive one-dimensional measure since $v>c/2$ and $h=2c$. Their LL inequality gives $L(x)\ge a+px$. The same diagonal also forces $U=U_1$ on $(0,m)$. All uses involving a.e. rows take common Lebesgue representatives so endpoint and target arguments may be coupled, as in the global theorem.

## Step 2. Determining the coefficients

The residual-measure result now gives $V=V_1$ above $v$, $U=U_1$ above $c$, and $P=P_0$ on $(0,m)\cup(v,c)$, $M=M_0$ on $(0,m)$. Lower LL diagonal inequalities give $U\le U_1$, $V\le V_1$ on $(0,h)$. Both mixed inequalities compare against targets at least $1/4>c$, where $U,V$ are already fixed. The allowed lower sources are affine. Therefore $P\le P_0$ and $M\le M_0$ for every a.e. accessible upper source $t<2h-1/2$; this includes $c$ and an interval on both sides.

The positive local multiplier forces $P+U+2V=2$ below $v$. The positive order multipliers force $P=U$ above $c$ and $M=V$ above $m$. At $x>h$ the lower local multiplier forces $L+W=1$; using lower partners below $h$ and targets near $h$ in LL gives $L(x)\le a+px$ and $W(x)\le b+qx$. Combining with $L+W\le1$ below $h$ and taking limits from both sides yields $a+b+(p+q)h=1$.

Immediately below $c$, $P_0\le U_1$ by ordering; immediately above $c$, $P=U_1\le P_0$ by the mixed inequality. Thus $U_1(c)=P_0(c)$ and $q=(p+q)h$. On $(m,v)$ the local equality and upper bounds $U\le U_1,\ P\le P_0$ give $V\ge V_0$; LL gives $V\le V_1$. Just above $v$, local feasibility with the fixed $U_1,P_0,V_1$ gives $V_1\le V_0$. Consequently $V_0(v)=V_1(v)$ and $a+b=q/2-(p+q)v=(p+q)m/2$. These three equations uniquely fix $p,q,w=a+b$ as displayed. The box constraints $U_1(0)\le1$ and $V_1(v)\le1$ give precisely the necessary scalar bounds $0\le a\le w+qv$.

Below $m$, the local equality determines $V=V_0$. On $(m,v)$ put $u=U_1-U$ and $z=P_0-P$. Local equality forces the displayed formula for $V=M$. There $M_0-V_0=r(t-m)$, $V_1-V_0=r(v-t)$, giving the two tent bounds, and $V\le1$ supplies the third cap. The tail bound on $\delta$ follows from $W\le b+qx$ and $L\le a+px$.

The above reasoning begins with sorted widths. For an original maximizing profile, sorting preserves its pointwise target maxima. The original source widths still satisfy $P\le P_0$ and $M\le M_0$ on the accessible source interval. Below $c$, the larger right width is strictly larger than $P_0$: on $(m,v)$ the largest possible $u$ is $2r(v-t)<2r(c-t)=U_1-P_0$, and the claim on the other intervals follows directly. Thus the larger width cannot occur originally as $P$. Below $m$ the larger left width $V_0$ is strictly larger than $M_0$. Everywhere else the two corresponding widths already coincide. This proves the original ordering up to null sets.

## Step 3. Converse

For the formulas, every lower height obeys $L(x)\le a+px$ and $W(x)\le b+qx$, and every upper offset obeys $U\le U_1$ and $V\le V_1$. These four affine bounds prove both LL rows. For a mixed row, the lower source is below $2h-1/2<h$, its upper target is above $1/4>c$, and its upper source obeys $P\le P_0$, $M\le M_0$. Inserting the affine expressions proves both inequalities. Local upper feasibility follows from equality below $v$, from $V_1\le V_0$ between $v$ and $c$, and from $P=U_1\le P_0$ above $c$. All signed boxes, width order and nonnegative arc lengths for the admissible scalar, tail and central ranges can also be checked at finitely many vertices: every displayed width and cap is affine in $a,t,u,z$ on each region. The standard-Python exact verifier six_width_face_caps.py enumerates these vertices in $\mathbb Q(\sqrt2)$.

The lower total is $w+rx$ below $h$ and 1 above $h$. On $(m,v)$ the upper total is always 2, and at other heights changing $a$ subtracts $2a$ from the two right widths and adds $2a$ to the two left widths. Thus the area is independent of all three choices of freedoms and equals the known construction's $E_*$.

## Stability in cutoff and in the strong integral norm

Let $A_j\to E_*$ be any sequence of feasible areas and denote the cutoffs by $h_j$. Then
$$ |h_j-h|\le 2\sqrt{E_*-A_j}\quad\text{eventually}. $$
Indeed the finite cutoff certificate places $h_j$ in the band of the continuum dual for all sufficiently large $j$. The function in the global upper bound has $B''(x)=-4/(7x^2-4x+4)^{3/2}\le-1/2$ there. Taylor's theorem about its maximum proves the estimate.

In addition the distance of the six widths to the complete face above tends to zero in the sum of the six $L^1$ norms. For the comparison extend upper widths by zero or truncate them to the common interval $(0,h)$. This is stability to the **set** of explicit maximizers. Even at exactly maximal area the free tail can be taken as $r(x-h)$ times independent Rademacher indicators on a fixed subinterval of $(h,1/2)$, giving no strongly convergent subsequence of the full profiles.

Here are the compactness details for the positive stability assertion.

1. First sort the widths. From any subsequence take a further one converging weak-* in each bounded coordinate. The limiting profiles are feasible, by integrating each linear row against nonnegative smooth tests compactly supported on valid heights. The endpoint and midpoint marginals of such tests are integrable, hence weak-* convergence passes all the rows. The area converges against the constant tests, since $h_j\to h$. By the classification the limit lies on the face, with some scalar $a$. Use this $a$ for the following comparison, while the free functions may depend on $j$.
2. Integrate the defects in the fixed-cutoff dual against its fixed positive measures as before. Their signed sum is $4(E_*-A_j)+O(|h_j-h|)$. When $h_j<h$, a row involving heights in the missing upper strip may have a negative defect after extension by zero. Its absolute integral is $O(|h_j-h|)$ because all widths are bounded and every endpoint and target marginal of the fixed dual has bounded density. Other rows have nonnegative defects. Thus the absolute defect of **each** weighted row tends to zero, and is $O(\sqrt{E_*-A_j})$. In particular every positive interval atom's Pexider equation has residual tending to zero in $L^1$ of its joint law.
3. A strict atom makes its sequences of endpoint and sum functions strongly precompact locally on each of its projections. To see this, use a rectangle $I\times J$ with closure in the support ellipse, where the joint density is bounded below. On $I$ the endpoint function is within $o(1)$ in $L^1$ of
$$ x\longmapsto |J|^{-1}\int_J [G_j(x+y)-F_j(y)]\,dy. $$
These averages are uniformly bounded and Lipschitz because translating an interval changes its measure of symmetric difference by at most twice the translation. Consequently they are uniformly precompact on $I$. For the sum projection use rectangles in $(x,s)$ coordinates and average $F_j(x)+F_j(s-x)$. A finite cover handles each compact subinterval. Every strong limit equals the already fixed weak-* limit. For a collinear atom, strong $L^1$ convergence on two of the affine projections and the small residual imply it on the third applicable projection by direct change of variable. Thus exactly the interval propagation in Step 1 gives local strong convergence on every interval in its displayed table.
4. In the missing lower interval $(v,c)$, choose lower partners in $(c,h)$ with sum in $(h,2h)$. On each sufficiently small compact subinterval of $x$ there is a fixed positive-length interval of such partners. Averaging its LL inequality and using the strong convergence of the partner and target bounds $(L_j-a-px)_+$ by an $o(1)$ quantity in $L^1$. Weak-* convergence to $a+px$ then makes the negative part vanish in $L^1$ as well. The weighted diagonal residual similarly gives strong convergence of $U_j$ below $m$ and between $v$ and $c$. The order and local residuals from Step 2 supply all other rigid coordinates away from $(m,v)$. Uniform boundedness extends local $L^1$ convergence to each whole open interval by omitting arbitrarily small endpoint neighborhoods.
5. For $x>h$ the local residual gives $L_j+W_j\to1$ in $L^1$. On compact subintervals, averaging LL against partners below $h$ and targets just below $h$ as in Step 2 bounds the positive parts of $L_j-(a+px)$ and $W_j-(b+qx)$ by $o(1)$ in $L^1$. Boundedness again covers the entire tail. Clip $a+px-L_j$ into $[0,r(x-h)]$ to obtain an admissible $\delta_j$. These upper-bound errors and the sum residual show that both tail widths are $o(1)$ away from the widths of this exact tail.
6. On $(m,v)$ the diagonal LL inequalities and the strong convergence of lower widths control $(U_j-U_1)_+$ and $(V_j-V_1)_+$ in $L^1$. The mixed inequalities averaged over a fixed short lower-source interval likewise control $(P_j-P_0)_+$ and $(M_j-M_0)_+$. The targets of these mixed rows are in a compact subinterval of $(c,h)$, where the relevant widths converge strongly. Set $u_j=(U_1-U_j)_+$, $z_j=(P_0-P_j)_+$. The local and order residuals imply $M_j$ and $V_j$ are both $o(1)$ in $L^1$ from $V_0+(u_j+z_j)/2$. Their three upper caps now show that the excess of $u_j+z_j$ above the specified tent bound goes to zero in $L^1$. Scaling down the two nonnegative coordinates when this bound is exceeded gives admissible $u_j,z_j$ with $o(1)$ total change. Steps 4–6 construct an exact optimizer at strong $L^1$ distance $o(1)$.
7. For the original unsorted widths, the maxima appearing at targets are exactly the sorted major widths. Averaging the original mixed source inequalities as above bounds $(P^{\rm orig}_j-P_0)_+$ and $(M^{\rm orig}_j-M_0)_+$ by $o(1)$ in $L^1$ on $(0,c)$ and $(0,m)$ respectively. On any compact subinterval of $(0,c)$ the admissible larger right width exceeds $P_0$ by a uniformly positive amount, by the strict gap in Step 2. The larger left width exceeds $M_0$ uniformly on compacts in $(0,m)$. Since the sorted arrays are already close to admissible arrays, the measure of swapped coordinates tends to zero locally on the strict-gap intervals. On their complements the two sorted widths are $o(1)$ apart by the order residuals. Boundedness then makes the sorted and original arrays $o(1)$ apart in $L^1$ overall.

Applying this argument to a putative subsequence separated from the face gives a contradiction. The stated distance-to-face convergence therefore holds for the original full sequence. An explicit strong $L^1$ modulus is not needed for this conclusion.
