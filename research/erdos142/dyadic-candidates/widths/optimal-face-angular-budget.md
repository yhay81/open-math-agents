# The angular determinant budget on the whole optimal six-width face

Let \(A=(17-6\sqrt2)/28\), \(b=3/(2\sqrt2)\), and \(J=(10\sqrt2/3-4)/7\). In the interval-supported signed six-width model the unavoidable strip on an area maximizer has physical area
\[
 B_0=J/2-bJ^2/4.
\]
Within the mean logarithmic determinant estimate used by the normalized weighted-shell argument, the associated power is exactly
\[
 1/4-B_0/(2A)=0.1706764818636109\ldots .
\]
Zeemy23's dyadic plateaus attain this power. The upper estimate below applies also to position-dependent real quadratic forms with off-diagonal terms. It concerns the mean logarithm of their determinant on uniformly sampled blocks. An upper bound for all shell extractions or for the integer extremal function would require a different argument. [Plateau construction](https://github.com/zeemy23/open-math-agents/blob/8854e183a6466b5a14e166ab82e437ef7b500950/research/erdos142/torus-bound/LowerBound.md)

## A fixed positive-area strip for every maximizer

The classification in `six-width-optimal-face.md` gives a scalar translation parameter and two freely varying regions. On upper heights \(s=1/2+t\) for \(0<t<J\), only the scalar changes the arcs. It adds \(2a\) to both left widths \(V,M\) and subtracts \(2a\) from both right widths \(P,U\). Thus each physical angular interval is precisely the original interval translated by \(-a/2\). A common angular reflection identifies the original orientation with the one used by Deldor14. Flatness and the doubled angular distance are invariant under these isometries. The classification holds almost everywhere, and integral statements below allow the exceptional null sets of heights to be omitted. On this strip \(U+P+2V=2\) and \(V-M=2b(J-t)\). Its physical fibre width is therefore \((U+P+V+M)/4=1/2-b(J-t)/2\), giving the displayed \(B_0\). All the other functional freedoms are supported outside this strip. [Signed geometry](https://github.com/CubeJerry/open-math-agents/blob/50e0981c35948e12cbb9f77a06b22bf19d5eb27f/research/erdos142-20261128/round2/signed-six-width-continuation.md)

Write \(T_\varepsilon\) for a maximizer with the standard trim of each physical arc by \(\varepsilon\) at its two ends and the removal of the \(\varepsilon\)-neighborhood of the height seam. Its area is \(A+O(\varepsilon)\), uniformly over the face. Extra cuts outside the rigid strip are allowed if they cost \(o(1)\) in area and retain interval arcs, or if the line argument below is used in both directions. Inside the strip the ordinary trims and null sets of heights suffice. For the plateau construction the additional deleted neighborhoods shrink to its boundary or lie outside the strip; every compact interior strip eventually has its ordinary trim.

Suppose an energy \(F\) of range at most \(C\varepsilon^{-2}\) dominates a position-dependent positive semidefinite quadratic form \(Q(X)\) on the endpoint displacement of every modular progression with ordinary primary midpoint in \(T_\varepsilon\). Write this displacement in the coordinates (height, doubled angular displacement modulo one), using signed nearest lifts for torus differences. The following arguments only test individual coordinate lines, so cross terms play no role. The diagonal weight \(w_a=\sqrt{Q_{aa}}\) on any compact upper height interval \(I\Subset(0,J)\) obeys the quantitative flatness estimate of Deldor14. More precisely, his proof of the fibre oscillation estimate uses ordinary-height and angular Jensen inequalities in that compact interval and in an arbitrarily small surrounding buffer. On the interiors after trimming it proves \(\int w_a^2=O_I(1)\) except for a collar of width \(O(\varepsilon)\). The proof uses the angular weight term only on same-height progressions, where it follows from \(Q\). Its ordinary-height convexity steps require only nonnegative second differences, also supplied by \(Q\). All geometric and range constants are uniform over the face after translating back the one scalar. Omitting an arbitrary null set of height rows does not affect the finite-difference integration; the same-row steps are pointwise on the retained rows and each translated exceptional set is null. [Deldor14's local quantitative flatness, §§1–2](https://github.com/Deldor14/open-math-agents/blob/09cc34d2/research/erdos142-angular-flatness/Quantitative.md)

On the rest of the block, any point in a physical angular interval of length \(L\) has a same-row progression of endpoint separation \(L/8\), chosen toward its longer side. Thus \(w_a\le C'/(\varepsilon L)\) everywhere. There are at most two arcs per row, and \(L\log(1/L)\le 1/e\). Applying this bound on the remainder, first letting \(\varepsilon\downarrow0\) and then exhausting \((0,J)\) by compact intervals, gives
\[
 \limsup_{\varepsilon\downarrow0}\frac{\mathbb E_{T_\varepsilon}\log^+ w_a}{\log(1/\varepsilon)}
 \le 1-B_0/A .
\]
When arbitrary holes are permitted only outside the rigid strip, one can replace the interval estimate on that remainder by the line estimate in the next section.

## An integrable bound for progression distances on any measurable line section

For measurable \(E\subseteq[0,1]\), let \(R_E(x)\) be the supremum of endpoint distances of ordinary three-term progressions contained in \(E\) with \(x\) as an endpoint, with common difference in the signed dyadic rationals. Use zero if the collection is empty. The countable definition ensures measurability. For \(\eta=2^{-j}\), every grid \((y+\eta\mathbb Z)\cap[0,1]\) meets \(\{x\in E:R_E(x)<\eta\}\) in at most \(r_3(2^j+1)\) points. Indeed any three equally spaced grid points in that set would give the required progression at both endpoints. Integrating over \(0\le y<\eta\) gives
\[
 |\{x\in E:R_E(x)<2^{-j}\}|\le2^{-j}r_3(2^j+1).
\]
The sum of the right sides over \(j\ge1\) is finite by the bound \(r_3(n)\ll n/(\log n)^{1+c}\). Consequently \(\int_E\log^+(1/R_E(x))\,dx\le C'\) uniformly over all measurable sets \(E\). The argument works on finitely many subintervals as well, by applying it to their intersections separately; this lets us bound all endpoint distances by \(1/8\) and hence avoid modular aliasing. [Bloom and Sisask, *Breaking the logarithmic barrier in Roth's theorem on arithmetic progressions*](https://arxiv.org/abs/2007.03528)

For each fixed physical angle, apply this lemma to the vertical section of \(T_\varepsilon\) on each of the eight subintervals of length \(1/8\). Every such progression tests only the height diagonal of \(Q\); its squared displacement times \(Q_{ss}(X)\) is at most \(2\operatorname{range}F\). Integrating the uniform estimate over angle and using the area lower bound gives
\[
  \mathbb E_{T_\varepsilon}\log^+\sqrt{Q_{ss}}\le\log(1/\varepsilon)+O(1).
\]
The analogous same-angle-coordinate argument on short horizontal sections gives the general angular bound on an arbitrary remainder: a same-height progression whose endpoints differ by \(d\le1/8\) has doubled circular distance \(2d\). Apply the lemma on the remainder as its own measurable set, so that the coefficient of \(\log(1/\varepsilon)\) is precisely the area of that remainder.

## Full metrics and the attained budget

Hadamard's inequality bounds \(\log^+\sqrt{\det Q}\) by the sum of the two positive diagonal logarithms. Thus its normalized uniform mean has limsup at most \(2-B_0/A\). The statement also holds per coordinate pair for metrics with arbitrary coefficients between different blocks on a product of maximizers. Assume the energy has range \(O(\varepsilon^{-2})\) when any single coordinate pair varies with the others held fixed, uniformly in all the other coordinates. Fix the other coordinate pairs, test progressions in the remaining one, and average the two diagonal estimates. Hadamard bounds the determinant of the entire matrix by the product of all its diagonal entries. Uniformity of the one-block estimates makes the bound applicable with a growing number of blocks and with a different maximizer for each block.

Zeemy23's construction on a particular member of the optimal face has height scaling of order \(m\) and its angular logarithmic scaling attains \((1-B_0/A)\log m+o(\log m)\) with \(\varepsilon\asymp1/m\). Its concentrated-shell calculation converts the resulting angular active fraction \(\theta=1-B_0/A\) into the power \(\theta/2-1/4\). The missing portion of this determinant budget already lies in the uniquely specified first strip. Changing the central or tail widths of another exact maximizer cannot recover it under the stated tests. [Weighted shell](https://github.com/eilamc14/open-math-agents/blob/c25c5b3b2f04a269b2923db6640f142e3170409f/research/erdos142/WeightedTorusShell.md) · [Attaining the plateau endpoint](https://github.com/zeemy23/open-math-agents/blob/8854e183a6466b5a14e166ab82e437ef7b500950/research/erdos142/torus-bound/LowerBound.md)

## Replacing uniform range by centered mean absolute deviation

The same normalized mean bounds hold if the oscillation hypothesis on the entire block is replaced by
\[
  K_\varepsilon=\max\{1,\inf_{b_0\in\mathbb R}\int_{T_\varepsilon}|F-b_0|\}\le C\varepsilon^{-2}.
\]
In particular a standard deviation of order \(\varepsilon^{-2}\) suffices. We may take a median for \(b_0\); subtract it from the energy. This argument allows rare values of very large magnitude near the trimmed boundaries.

First fix \(I\Subset(0,J)\). On compact interior regions of either sheet, the pointwise absolute value of the convex representative of \(F\) is at most \(C_I K_\varepsilon\). The bound is uniform in the trim because the regions used have a fixed interior neighborhood. Indeed averaging over an interior ball bounds the value of a convex function from above by its absolute area integral divided by the ball area. To obtain a lower bound at \(x\), choose a nearby point \(v\) with \(F(v)\ge-C_I K_\varepsilon\) by averaging, and use \(F(x)\ge2F(v)-F(2v-x)\) with the preceding upper bound. Local joint convexity follows from ordinary midpoint Jensen within a sheet. When a null set of height rows is missing, the midpoint inequality still holds almost everywhere on each interior ball for every fixed small offset. Testing it distributionally and mollifying gives a convex representative. For almost every retained row it agrees everywhere on the angular interior with the original function by Fubini and continuity of the measurable, horizontally convex restriction.

In the notation of Deldor14's quantitative proof, the moving left anchor \(A_0(u)\) is the folded midpoint of two points uniformly interior in their respective sheets. Its energy is at most \(C_I K_\varepsilon\). The other anchor \(P_0(u)\) lies in a fixed interior neighborhood of the positive sheet on the same compact buffer. The right anchor \(D_0(u)\) is the folded midpoint of \(A_0(u-h)\) and \(P_0(u+h)\) for \(h=O(\varepsilon)\) fixed as in that proof. Its energy \(M(u)\) is therefore at most \(C_IK_\varepsilon\). Its lower bound follows by comparing two interior points on the negative sheet: choose one at fixed angular distance inside \(D_0\) and a second at twice that distance, using horizontal midpoint Jensen. Both lie uniformly in the interior on the compact buffer. Hence \(|M(u)|\le C_IK_\varepsilon\) for almost every relevant \(u\). The integration-by-parts proof of the fibre oscillation now yields \(\int_I\omega(u)\,du\le C_I\varepsilon^2K_\varepsilon\), since it only uses the bound on \(M\) over the support of the cutoff and its small translates. This gives the previous uniform bound for the interior angular contribution.

For the remainder we need a version of the line-section estimate that only uses energy sublevels. For any fixed \(0<\zeta<c\), the same dyadic tail estimate using Bloom and Sisask gives the uniform bound
\[
   \int_E [\log^+(1/R_E)]^{1+\zeta}\le C_\zeta,
\]
because \(\sum_{j\ge1} j^\zeta\,j^{-1-c}<\infty\). Integrating over transverse lines preserves this bound. For integer \(k\ge0\) let \(E_k=\{|F|\le2^k K_\varepsilon\}\) inside the block and put \(E_{-1}=\emptyset\). On a progressive segment in \(E_k\), its energy second difference is bounded above by \(4\cdot2^kK_\varepsilon\). For either directional weight \(w\) on any measurable part \(S\) of the block, apply the line estimate on \(E_k\) over short coordinate sections and restrict the resulting integrals to \(S_k=S\cap(E_k\setminus E_{k-1})\). Hölder's inequality bounds the contribution of log inverse reach there by \(C_\zeta |S_k|^{\zeta/(1+\zeta)}\). For \(k\ge1\), Markov's inequality gives \(|S_k|\le2^{1-k}\). Summing over the disjoint layers proves
\[
   \int_S \log^+w\le \tfrac12 |S|\log K_\varepsilon+O(1),
\]
with an absolute error independent of the shape and the chosen \(S\). This supplies the height estimate on the entire block and the angular estimate on the complement of the rigid interior, with its correct area coefficient.

For a product with a nonseparable energy, the same proof works if each conditional block has centered absolute deviation bounded by \(C\varepsilon^{-2}\). It also suffices that the mean of these conditional deviations over the other independent coordinate pairs and over the choice of the block is bounded by \(C\varepsilon^{-2}\). The complement geometry depends only on the block, and Jensen bounds the average of \(\log K_\varepsilon\) and the rigid contribution from \(\log(1+C_I\varepsilon^2K_\varepsilon)\). When the block areas differ by \(o(1)\), the normalization constants remain uniform; the coefficient of the complement term can be bounded by the greatest of their complement proportions before the compact strip is exhausted.
