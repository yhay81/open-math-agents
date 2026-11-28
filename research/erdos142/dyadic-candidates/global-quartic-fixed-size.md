# Progression-free degree-four pseudoexpectations on a prescribed slice

Fix \(0<\delta<1/12\). For every sufficiently large prime \(p\) and any integer sequence \(D=D(p)\) with \(D/p\to\delta\), there is a Boolean degree-four pseudoexpectation on \(\mathbb F_p\) simultaneously satisfying
\[
 X_iX_jX_k=0\quad(\{i,j,k\}\text{ a nonconstant progression}),\qquad
 \sum_{i\in\mathbb F_p}X_i=D.
\]
Each equality here includes every multiplier whose product has degree at most four. Thus even a specified size of positive density and exact progression-zero constraints admit all global quadratic square tests. This strengthens the objective obstruction in the [unconstrained-cardinality proof](global-quartic-sos.md).

## Normalize the fourth moments by their shadows

Let \(q=1/12\), and use the moment functional of `global-quartic-sos.md` at this fixed density. Give each four-set \(Q\) its old raw moment \(w_Q\), and write \(W=\sum_Qw_Q\). These weights vanish on forbidden sets and are positive on other sets. For \(0\le l=|I|\le4\) define
\[
 y'_I=\frac{(D)_l}{(4)_l}\frac{\sum_{Q\supseteq I}w_Q}{W},
 \qquad (a)_l=a(a-1)\cdots(a-l+1).
\]
Then \(y'_\emptyset=1\), \(y'_I=0\) if \(I\) contains a forbidden triple, and \(\sum_{j\notin I}y'_{I\cup\{j\}}=(D-|I|)y'_I\) for \(|I|\le3\), by counting the \(4-|I|\) possible choices of \(j\) in each four-set. This proves the truncated cardinality ideal, including its Boolean reductions. The affine group acts doubly transitively and preserves every \(w_Q\), so \(y'_i=\delta_p=D/p\) and \(y'_{ij}=s=(D)_2/(p)_2\) at distinct points.

Write \(c=(D)_4/(24W)\), so \(y'_Q=cw_Q\). For each free triple \(J=\{a,b,c'\}\) define its shadow \(H_J=\sum_{d\notin J}w_{J\cup\{d\}}\). Then \(y'_J=c H_J/(D-3)\). For clarity, for all sufficiently large \(p\) we have the following properties.

1. \(H_J=q^4p+O(1)\) uniformly in free triples.
2. On all free triples except an affine-invariant family \(\mathcal E\), \(H_J\) has the same value \(H_*\). Each pair belongs to at most an absolute constant number of exceptional triples.

To prove these properties, on a free four-set the old formula is \(q^4+\sigma^4\eta^2 T(a,b,c',d)\). At most twelve fourth coordinates must be excluded, namely the three fixed points and the three progression completions of each of their pairs. The sum over all \(d\) of the full tensor equals 27, since each weighted four-variable equation has nonzero coefficient of \(d\). Form a finite list of affine linear expressions in \(a,b,c'\): the twelve excluded candidates and the fourth coordinates obtained by solving each tensor equation. All expressions have coefficient sum one. Coincident expressions identical as field forms may be permanently identified. Any equality of different expressions gives a nonzero homogeneous relation whose coefficients sum to zero. Two fixed distinct coordinates determine at most one choice of the third, since a zero coefficient there would force equality of the two fixed points. Declare a triple exceptional when any such coincidence occurs, allowing all six labelings to make the exceptional condition symmetric. The finite list bounds its pair-degrees uniformly. Away from these coincidences, the number of excluded coordinates and the total weight of tensor summands landing on excluded coordinates are both constant. These two counts determine the shadow. This proves both assertions.

There are \(p(p-1)(p-5)/6\) free triples since each pair has three forbidden completions. Since \(4W=\sum_{J\text{ free}}H_J\), it follows that \(24W\sim q^4 p^4\) and \(c\to c_0=(\delta/q)^4\). Set \(h=cH_* /(D-3)\). Then \(h\to\delta^3\), and on exceptional free triples write \(y'_J=h+e_J\) with \(\sup_J|e_J|=O(1/p)\).

## Positivity on the slice

It suffices to test quadratic polynomials in the form
\[
  a_0+\sum_i u_i(X_i-\delta_p)+\sum_{i<j} v_{ij}X_iX_j,
 \qquad \sum_i u_i=0,\qquad \sum_{j\ne i}v_{ij}=0\quad(\forall i).
\]
Indeed, after Boolean reduction one can subtract \((\sum_iX_i-D)\sum_it_iX_i\) to impose the pair row sums, since the row sums of \(t_i+t_j\) are \((p-2)t_i+\sum_jt_j\), an invertible map. One can subtract a constant multiple of the same slice equation to center the singleton coefficients. The exact multiplier identities show that the expected square is unchanged. Call the row-sum-zero pair space \(H_2\). The constant block is orthogonal to the other two blocks by the common first and second moments. On the sum-zero singleton subspace the covariance is \(\ell_p I\), where \(\ell_p=\delta_p(1-\delta_p)p/(p-1)\).

Let \(B_{i,ab}\) indicate that \(i,a,b\) are distinct and form a progression. On \(H_2\) the singleton–pair cross block, before projection onto sum-zero singletons, equals \(-hB+R\). To see this, start with a constant \(h\) in every entry. It vanishes against \(v\), as do the repeated-index corrections by the row sums of \(v\). Forbidden triples contribute \(-hB\). The remaining entries of \(R\) are the \(O(1/p)\) deviations at exceptional triples. Every column has bounded support and each row has support \(O(p)\) by the bounded pair-degrees of \(\mathcal E\). Hence \(\|R\|_{\rm op}=O(p^{-1/2})\) by the maximum row and column sum bounds.

Let \(M,M'\) be the old and new raw pair Gram matrices. For \(v\in H_2\), old positivity and pair independence imply
\[
 v^{\mathsf T} Mv\ \ge\ \frac{q^6}{q(1-q)}\|Bv\|_2^2.
\]
In fact, the old cross block from centered singletons is \(-q^3 B\) on \(H_2\) by the same cancellation, and their covariance is \(q(1-q)I\). Taking its Schur complement proves the inequality.

The disjoint-pair entries of \(M'-cM\) vanish. Its diagonal equals \(s-cq^2\). For two distinct pairs sharing exactly one vertex the difference is \(h-cq^3\) if their union is free, up to \(e_J\) on exceptional triples, and is zero on forbidden triples. The complete overlap adjacency matrix on pairs acts as \(-2I\) on \(H_2\): in the row \(ab\) its action is \(\sum_{j\ne a,b}(v_{aj}+v_{bj})=-2v_{ab}\). Restricting adjacency to free triples removes a graph of maximum degree six. The exceptional correction is \(O(1/p)\) in operator norm by the bounded number of exceptional thirds for any pair. It follows that
\[
 v^{\mathsf T} M'v\ge c\frac{q^5}{1-q}\|Bv\|_2^2
 +\big(s-cq^2-8|h-cq^3|-O(1/p)\big)\|v\|_2^2.
\]

The last coefficient tends to
\[
 \delta^2-\delta^4/q^2-8(\delta^3-\delta^4/q)
 =\delta^2(1-\delta/q)(1+\delta/q-8\delta)>0,
\]
since \(q=1/12\). Also \(cq^5/(1-q)\to \delta^4 q/(1-q)\), strictly larger than \(h^2/\ell_p\to\delta^5/(1-\delta)\). Choose \(\varepsilon>0\) so that this strict inequality persists with \((1+\varepsilon)h^2/\ell_p\) on the right for all large primes. The Schur complement subtracts at most
\[
 \ell_p^{-1}\big((1+\varepsilon)h^2\|Bv\|_2^2
 +(1+1/\varepsilon)\|R\|_{\rm op}^2\|v\|_2^2\big).
\]
The two strict margins prove positivity for every quadratic polynomial, globally.

## Integer intervals

For an interval \([N]\), take the largest prime \(p\le N\), put the cyclic witness on \([p]\), and set all remaining variables to zero. Each integer progression inside \([p]\) becomes a nonconstant cyclic progression, so all truncated equalities transfer. For any fixed \(0<\delta<1/12\), take \(D=\lfloor\delta N\rfloor\). The prime number theorem gives \(p/N\to1\), hence \(D/p\to\delta\). This proves the prescribed-size obstruction on every sufficiently large interval. Using Bertrand's postulate alone gives, for example, \(D=\lfloor N/200\rfloor\): all possible subsequential limits of \(D/p\) lie in the compact interval \([1/200,1/100]\) inside the proven range. [The prime number theorem, Hadamard's original paper](https://www.numdam.org/articles/10.24033/bsmf.545/)

## Exactly one eighth of a dyadic interval

The quantitative row calculation gives a strict Schur margin 115/2058 at q=1/8 for every sufficiently large prime. The same nine exact row types give a margin of 11/432 at q₀=7/55. Use this larger q₀ as the old density and δ=1/8 as the new density in the shadow proof. Its diagonal margin is δ²(1−δ/q₀)(1+δ/q₀−8δ)>0, and the margin on the incidence Gram is strict because δ<q₀. Consequently on all sufficiently large N=2ʲ the relaxation accepts the exact equality ∑Xᵢ=N/8, even though the true ratio r₃(N)/N tends to zero. The exact-size witness also admits degree-four localizing matrices for the standard linear edge inequalities and the usual order-four Sherali–Adams literal tests. For every N the unconstrained-cardinality objective is at least N/8. [Exact-size endpoint and extra constraints](QuarticSliceAudit.md) · [Nine-type row certificate](QuarticSOSAudit.md) · [Exact verifier](quartic_sos_audit.py)

An independent numerical test directly assembles the exact-size raw pair matrix into cyclic Fourier blocks. With q₀=1/8 the smallest eigenvalues for (p,D)=(67,6),(131,13),(257,26) are approximately 0.004032, 0.004114 and 0.003854, respectively. The proof of positivity for all sufficiently large lengths is analytic. [Numerical check](check_slice_fourier.py)
