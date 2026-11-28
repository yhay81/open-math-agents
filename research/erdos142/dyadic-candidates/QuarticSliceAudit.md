# Prescribed size through density \(1/8\)

The [fourth-shadow argument](global-quartic-fixed-size.md) and the [strict quartic moment bound](QuarticSOSAudit.md) together give the following statement. If \(0<\delta\le 1/8\) is fixed, then for all sufficiently large \(N\) the Boolean degree-four SOS system on \([N]\) with every 3AP forbidden admits a pseudoexpectation with the exact equality \(\sum_{i\le N}X_i=\lfloor\delta N\rfloor\), including all degree-allowed multiples. It can additionally satisfy the usual order-four Sherali–Adams lifts and the degree-four localizing matrices for the linear edge inequalities \(\sum_{i\in e}X_i\le2\).

## Audit of the shadow and the endpoint

For \(p>128\) the signatures in the quartic audit are independent of \(p\). For the same matrix \(A\), its lower bound
\[
 1-\frac{[z(1-z)]^2}{4(2z^2/3)}
   -\sum_{\rm row}\left|E_{ij}+z(1-z)A_{ij}-(2z^2/3)(A^2)_{ij}\right|
\]
is continuous for \(0<q<1\) and equals \(115/2058>0\) at \(q=1/8\). Consequently choose a fixed \(q_*>1/8\) sufficiently close to \(1/8\) so that this bound remains positive and \(z_*=q_* /(1-q_*)<1/6\). For a rational choice, substitution of \(q_*=7/55\), \(z_*=7/48\) in the nine rows gives the lower margin \(11/432>0\), also checked by the verifier. The raw free fourth weights are \(q_*^4(1+z_*T)\).

For a free triple the fourth slot excludes the three chosen points and the nine possible progression completions of their pairs. Every tensor summand fixes exactly one fourth slot, and its total coefficient summed over that slot is 27. Each candidate slot is a rational affine expression in the three chosen points with coefficients summing to one. Equality between two distinct such expressions is a nonzero linear relation of coefficient sum zero. If two coordinates are fixed and distinct, this determines at most one value of the third. If the third coefficient vanishes, the relation forces the two fixed points equal. Taking the finite union over expression pairs and over labelings proves bounded pair-degree of the exceptional triples uniformly in all sufficiently large \(p\). Outside this family all free triple shadows coincide; inside the family their deviations from the common value are uniformly \(O(1)\) before rescaling and \(O(1/p)\) after rescaling. Affine invariance gives exact common single and pair moments after shadow normalization.

The row-sum-zero pair reduction and Schur comparison in the fixed-size argument use the two limiting strict gaps
\[
 \delta^2(1-\delta/q_*)(1+\delta/q_*-8\delta)>0,\qquad
 \delta^4\frac{q_*}{1-q_*}-\frac{\delta^5}{1-\delta}>0.
\]
For \(\delta\le1/8\) the last factor in the first gap is at least \(\delta/q_*\). This proves the endpoint for any sequence \(D/p\to\delta\). No uniform lower bound as \(\delta\) tends to zero is asserted.

For the interval transfer choose the largest prime \(p\le N\); the prime number theorem implies \(p/N\to1\). Embed the labels of \([p]\) bijectively in \(\mathbb F_p\), and set the other interval variables to zero. Any ordinary 3AP using only these labels is a nonconstant cyclic 3AP, while a monomial using an omitted label vanishes. This direction of transfer retains the exact cardinality \(D=\lfloor\delta N\rfloor\). The cyclic system can forbid additional progressions.

## Linear edge localizers on the slice

Write \(u\perp\mathbf1\); the exact size constraint allows any affine polynomial to be represented by \(a_0+\sum u_iX_i\). This also makes the constant orthogonal to \(\sum u_iX_i\) before insertion of the edge weight. Let \(\delta_p=D/p\), \(s=(D)_2/(p)_2\), \(h\) be the generic triple weight, and \(M_e(i,j)\) count the elements of \(e\) completing the distinct pair \(i,j\), with zero diagonal. In the localizing matrix of \(2-\sum_{i\in e}X_i\), the constant diagonal is \(2-3\delta_p\) and the cross functional is \(-(\delta_p-s)\sum_{i\in e}u_i\).

Restricted to \(\mathbf1^\perp\), the singleton block is
\[
 (2\delta_p-5s+3h)I+(-\delta_p+3s-2h)\operatorname{diag}(1_e)
     +hM_e+O_{\rm op}(1/p).
\]
To check it, the unrestricted raw diagonal is \(2\delta_p-3s-(\delta_p-s)1_e(i)\). For \(i\ne j\), the off-diagonal entry is
\[
 (2s-3h)-(1_e(i)+1_e(j))(s-h)+hM_e(i,j)+O_{\rm ex}(1/p).
\]
The constant and row-plus-column terms vanish on the balanced subspace when their diagonal entries are included. The exceptional correction has boundedly many nonzero entries on every row, since \(e\) contains only three points and each pair with a fixed element of \(e\) has bounded exceptional degree. The displayed formula follows. The nonnegative matrix \(M_e\) has row sum at most nine.

Since \(s\to\delta^2\) and \(h\to\delta^3\), subtracting the squared cross functional over the constant diagonal gives a lower bound for the Schur eigenvalues of
\[
 \delta\left((1-\delta)^2-9\delta^2-
       \frac{3\delta(1-\delta)^2}{2-3\delta}\right)+o(1)>0 .
\]
For \(0<\delta\le1/8\), the first two terms in parentheses sum to at least \(5/8\) and the last term is at most \(3/13\). After zero extension, a partially retained edge inequality is a sum of Boolean box inequalities or a positive constant; the Boolean localizers are already valid by the degree-four square tests.

## Four-point assignment consistency

For free triples the moment is \(\delta^3+o(1)\) uniformly, and each raw fourth moment lies between zero and \((\delta^4+o(1))(1+12z_*)\); forbidden triples and their fourth extensions vanish. Here the bound \(T\le12\) on distinct points is proved in the quartic audit. Since \(\delta(1+12z_*)<3/8\), a three-positive assignment has nonnegative probability after prescribing a fourth, and the conditional inclusion probability of that fourth point is below \(1/2\). The remaining occupancy counts follow uniformly by inclusion–exclusion using the exact singleton and pair moments: for two, one, and zero specified positives the lower bounds are respectively \(\delta^2-2\delta^3+o(1)\), \(\delta-3\delta^2-\delta^3+o(1)\), and \(1-4\delta-4\delta^3+o(1)\). These local laws are mutually consistent.

Given an assignment on at most three coordinates with \(k\le2\) positives, its probability is at least \(\delta^k(1-3\delta)+o(1)\); the joint probability with an additional positive is at most \(\delta^{k+1}+o(1)\). Thus every additional conditional inclusion probability is below \(1/2\) uniformly for all large \(p\). If two vertices on a forbidden edge are prescribed positive, its third vertex is forced absent. Otherwise its conditional expected occupancy is at most two. This proves the usual Sherali–Adams multiplications of edge constraints by assignment indicators of degree at most three. The exact cardinality identities already apply to all such indicators.
