# Prescribed cardinality for the degree-five progression system

There is an absolute \(\delta_0>0\) such that for every fixed \(0<\delta<\delta_0\), every sequence of large primes \(p\), and every sequence of integers \(D\) with \(D/p\to\delta\), the Boolean degree-five progression system on \(\mathbb F_p\) admits a pseudomoment functional with \(\sum X_i=D\) exactly. All degree-allowed multiples of this and the progression equations vanish. The functional is positive on every quadratic square, on the two atom localizers \(X_i P^2,(1-X_i)P^2\), and on \((2-\sum_{i\in e}X_i)P^2\) for quadratic \(P\) and proper progression \(e\). In an interval \([N]\), the corresponding exact size can be \(\lfloor\delta N\rfloor\) for every sufficiently large \(N\).

We use the [quintic construction](QuinticSOS.md), including its notation \(q,K,z,U,B,\mathcal N\). Reserve strict positive margins in that construction and treat \(q,K\) as fixed absolute constants. Throughout this argument \(p\) is sufficiently large depending on \(\delta\). Constants in \(O,\ll,\asymp\) can depend on the fixed \(q,K\), independently of small \(\delta\). An error denoted \(o_p(1)\) can depend on fixed \(\delta\). Write \(k=Kz\le1\), and \(f(S)=1\) for a progression-free set of distinct points and zero otherwise.

## Successive shadows

Let \(w_S\) be the old raw quintic moment for each five-set, and let \(W=\sum_{|S|=5}w_S\). For \(l=|I|\le5\) set
\[
 Y_I=\frac{(D)_l}{(5)_l}\frac{\sum_{S\supset I}w_S}{W},\qquad
 \lambda_5=(D)_5/(120W),\quad d=D/p .
\]
Then \(\sum_{v\notin I}Y_{I\cup v}=(D-l)Y_I\) for \(l\le4\), and \(Y_I=0\) on forbidden supports. Write \(\Psi\) for the resulting functional. Affine invariance gives \(Y_i=d,\ Y_{ij}=s=(D)_2/(p)_2\). Of the \(p^5+O(p^4)\) ordered distinct five-tuples all but \(O(p^4)\) have no progression and no four-variable orbit relation. Hence \(120W\sim q^5p^5\) and \(\lambda_5\to(\delta/q)^5\).

We record two uniform shadow estimates.
\[
 \begin{split}
 Y_Q&=\lambda_4 q^4f(Q)(1+kU(Q))+
       O(\delta^4/p)\,1_{\mathcal W_4}(Q),\quad |Q|=4,\\
 Y_J&= h f(J)+O(\delta^3/p)\,1_{\mathcal W_3}(J),\quad |J|=3,
 \end{split} \tag{1}
\]
where \(\lambda_4\to(\delta/q)^4,\ h\to\delta^3\), and each \(\mathcal W_r\) is contained in the union of a bounded number of nontrivial homogeneous affine relations \(\sum c_i x_i=0,\ \sum c_i=0\), including all permutations. In particular at most \(O(p)\) four-sets on a fixed pair are exceptional, and at most \(O(1)\) triples on a fixed pair are exceptional.

Here are details of uniformity and of the exceptional support. For free \(Q\), its extension slot runs over all but the four prescribed points and at most 18 possible progression completions of their pairs. On allowable extensions the old integrand divided by \(q^5\) equals \(1+kU(Q)+k\sum_{R\in{Q\choose3}}U(R,x)\). Each of the latter tensors, summed over all \(x\), equals 6. Dividing by \(D-4\) in the contraction, the leading value on \(Q\) is \(\lambda_5 q^5 p(1+kU(Q))/(D-4)\) with a uniformly \(O(\delta^4/p)\) error. The exact value is determined by coincidences among a fixed list of affine expressions for excluded slots and for solutions of the orbit rows, together with incidences internal to \(Q\). Every slot expression has coefficient sum one. Away from all nontrivial equalities among them and all nontrivial internal relations, \(U(Q)=0\), and the shadow is constant. Use this exact generic constant as \(\lambda_4 q^4\); the resulting error still has the required size and occurs only on the finite union of walls. The forbidden case has both leading value and actual value zero.

Contract once more. On each free triple only \(O(1)\) extension slots produce a progression or satisfy \(U(J,x)\ne0\). Summing the first error in (1) over at most \(p\) slots and dividing by \(D-3\) contributes \(O(\delta^3/p)\), even for exceptional triples. The exact equality pattern on the four-set depends on finitely many homogeneous affine relations. For any triple, those that use the fourth slot have a unique affine candidate for that slot. Outside the internal triple relations and nontrivial pairwise equalities among these candidates, the numbers of occurrences of every equality pattern are constant: one class of generic slots and one for each distinct exceptional candidate. Consequently all generic triple shadows coincide. Use their exact value \(h\). A nontrivial wall with two fixed distinct inputs either determines the third slot or forces the two inputs equal. The analogous statement for four-sets leaves at most one free parameter when two inputs are fixed. Over all sufficiently large primes the lists and identifications of proportional forms are stable. This proves (1).

## A norm on balanced quadratics

In the global space call \(P=c+\sum u_a X_a+\sum_{a<b}v_{ab}X_aX_b\) balanced when \(\sum u_a=0\) and every pair row sum \(\sum_{b\ne a}v_{ab}=0\). In the conditional space \(X_i=1\), use the same conditions on the vertices other than \(i\), with \(v\) supported only on pairs not in the link of \(i\). Call this the allowed balanced basis. Define
\[
 \|P\|_*^2=c^2+\delta\|u\|^2+\delta^2\|v\|^2+
                              Kq\delta^4\mathcal N(v)^2. \tag{2}
\]
In either balanced basis the corresponding functional satisfies
\[
       c_1\|P\|_*^2\le \Psi(P^2)\le C_1\|P\|_*^2,\qquad
       c_1\|P\|_*^2\le \Psi_i(P^2)\le C_1\|P\|_*^2                \tag{3}
\]
respectively, where \(\Psi_i(f)=\Psi(X_i f)/d\). The constants are independent of small fixed \(\delta\) once \(p\) is sufficiently large. We prove the two estimates separately.

**Global estimate.** Constants are orthogonal to singles and pairs by exact transitivity. The singleton covariance on the balanced subspace is \(d-s\asymp\delta\). The cross to a balanced pair vector equals \(-h Bv+Rv\), where \(\|R\|=O(\delta^3/\sqrt p)\). Indeed the generic triple weight cancels by \(\sum v=0\); repeated indices give the common pair weight and cancel row by row. The error in (1) has bounded column support and \(O(p)\) row support.

For the pair matrix compare to \(\lambda_4\) times the old raw pair matrix. On balanced \(v\), its old quadratic form is bounded above and below by absolute constant multiples of \(q^2\|v\|^2+Kq^5\mathcal N(v)^2\), by the old proof: the raw pair polynomial equals \(\sigma^2\sum v_{ab}Z_aZ_b\). On disjoint pairs the error in the comparison has norm \(O(\delta^4)\) by the first wall bound in (1). The new minus scaled old diagonal is \(s-\lambda_4q^2=\delta^2-\delta^4/q^2+o_p(1)\). The overlap contribution from the common free triple value has norm \(O(\delta^3+\delta^4/q)\) on the balanced space: complete overlap adjacency acts as \(-2I\), and deleting forbidden triples removes at most six neighbors per row. The exceptional triple errors have norm \(O(\delta^3/p)\) there. Thus the pair form, before the singles–pairs correction, is comparable on both sides to the pair part of (2), for \(\delta\) sufficiently small compared with \(q\). Its positive coefficient on \(\mathcal N(v)^2\) is a fixed multiple of \(Kq\delta^4\). The cross bound \(O(\delta^3)\big(\mathcal N(v)+\|v\|\big)\) costs at most \(O(\delta^5)(\mathcal N(v)^2+\|v\|^2)\) on absorbing it into a fixed fraction of the singleton diagonal. This proves (3) globally.

**Positive conditional estimate.** Distinct other singletons have mean \(s/d=(D-1)/(p-1)\). On allowed pairs write \(Y_{iab}/d=s_i+O(\delta^2/p)\,1_{\mathcal W_3}(i,a,b)\), where \(s_i=h/d\to\delta^2\). On a link pair the raw moment is zero. The exceptional pairs form a graph of bounded degree. Thus the balanced singleton form has leading diagonal \(s/d-s_i\asymp\delta\), with a link correction bounded by \(3s_i\), and an \(O(\delta^2/p)\) error. Its cross with the constant vanishes. The constant–pair functional has norm \(O(\delta^2/\sqrt p)\): the common \(s_i\) cancels and at most \(O(p)\) exceptional pairs remain.

For the conditional pair matrix on disjoint pairs the comparison to \(\lambda_5 q/d\) times the old **positive conditional** raw matrix is exact. On the allowed balanced subspace the old pair quadratic form is again comparable to \(q^2\|v\|^2+Kq^5\mathcal N(v)^2\) by the conditional bounds in the old proof, since the raw pair polynomial again equals its standardized quadratic part times \(\sigma^2\). The new minus scaled old diagonal is uniformly \(\delta^2-\delta^4/q^2+o_p(1)\). At an overlap \(ab,ac\) the difference, apart from a uniform \(O(\delta^3/p)\) error, is
\[
 \big(\lambda_4 q^4/d-(\lambda_5 q/d)q^3\big)
       f(i,a,b,c)(1+kU(i,a,b,c)).
\]
Its coefficient is \(O(\delta^3+\delta^4/q)\). On allowed balanced pairs the complete overlap graph still acts as \(-2I\); from it the free condition removes at most a bounded number of neighbors per row (only \(b,c\) can be a link and only \(a,b,c\) can be an ordinary progression). The orbit term is also sparse at overlaps because every orbit equation fixes \(c\) for fixed \(i,a,b\). The \(O(\delta^3/p)\) remainder has at most \(2p\) possible entries per row, hence contributes \(O(\delta^3)\) in norm. The conditional pair block therefore has the same two-sided comparison as in the global case.

For the conditional singles–pairs cross use the first line of (1) with slots \(i,w,a,b\), divided by \(d\). Its error on distinct slots has Hilbert–Schmidt norm \(O(\delta^3)\): with \(i\) fixed the union of the walls among the other three slots has \(O(p^2)\) points, and each entry is \(O(\delta^3/p)\). In the main term, of scale \(\lambda_4q^4/d=O(\delta^3)\), replace \(f(i,w,a,b)\) by
\[
      1-B_{w,ab}-[w\sim_i a]-[w\sim_i b].
\]
The difference occurs if there are two links at \(w\), or an ordinary triple and a link; these have bounded row and column support as proved for (2) of the quintic construction. The constant and both complete link terms cancel by the pair row sums. Restoring the excluded repeated slots in these cancellation terms causes only bounded-degree link corrections and common repeated weights which cancel. More explicitly, the constant on distinct slots has sum \(-\sum_{b\ne w}v_{wb}=0\), and deleting \(a=w\) or \(b=w\) in the link sum produces a sum supported on incident link pairs, which vanish in the allowed pair basis. On the orbit term, the free restriction changes \(U_i\) only by a sparse operator as in that same proof; the remaining matrix has directional bound \(O(\mathcal N(v))\). The actual repeated entries of the cross block are \(Y_{iab}/d\) on \(w=a,b\). Their common value \(s_i\) cancels, and the exceptional remainder has Hilbert–Schmidt norm \(O(\delta^2/\sqrt p)\). This bounds the entire cross by \(O(\delta^3)(\mathcal N(v)+\|v\|)+o_p(1)\|v\|\), which is absorbed exactly as in the global proof. The constant–pair error also costs \(o_p(1)\|v\|^2\). This completes (3).

Every global quadratic can be made balanced modulo \(\sum X_i=D\) by subtracting multiples of the slice equation by affine polynomials. With \(n\) vertices, the row sums of \(t_a+t_b\) on full pairs are \((n-2)t_a+\sum t\), an invertible map. In the positive conditional space there are \(n=p-1\) other vertices, with exact outside size \(D-1\). Remove the link pairs using the conditional progression equations. The link is undirected and exactly 3-regular. The corresponding row-sum map on allowed pairs is
\[
 (n-5)I+\mathbf1\mathbf1^{\mathsf T}-A_i .
\]
Its eigenvalue on constants is \(2(n-4)\); on the mean-zero subspace the inverse norm is \(O(1/p)\) since \(\|A_i\|\le3\). Thus the same reduction works. The prescribed slice and conditional link equations preserve squared values in the allowed truncation. This proves all global and positive atom square tests.

## A comparison only for balanced polynomials outside the root

If \(P\) is balanced in raw coordinates and uses no variable \(i\), then
\[
            d\Psi_i(P^2)\le C_2(\delta+\delta/(Kq))\,\Psi(P^2). \tag{4}
\]
Balanced on a subset of the vertices is sufficient, since coefficients can be extended by zero. To verify (4), remove link pairs from \(v\), obtaining \(v^*=P_i v\). Its row sums \(r\) have norm \(O(\|v\|)\), because the original row sums are zero and at most three entries were removed per vertex. Solve the allowed row-sum map above for \(t\) with right-hand side \(r\). Then
\[
 \|t\|\ll\|v\|/p,\qquad
 \sum_a t_a=-\frac{(Bv)_i}{n-4}.
\]
The second identity follows by summing all row equations. Subtract the allowed-pair vector \(t_a+t_b\) from \(v^*\) to get the allowed balanced vector \(v'\). This costs at most \(O(\|v\|/\sqrt p)\) in Euclidean norm. Each pushforward defining \(\mathcal N\) has norm \(O(\sqrt p)\) before restriction; link deletion itself costs \(O(\mathcal N(v)+\|v\|)\) in (5) of the quintic proof. Hence
\(\|v'\|\ll\|v\|\), \(\mathcal N(v')\ll\mathcal N(v)+\|v\|\).
On the positive conditional slice the removed polynomial equals
\((D-2)\sum t_aX_a\). After balancing its singleton coefficients its constant shift is
\[
 \frac{(D-1)(D-2)}n\sum_a t_a=O(\delta^2 |(Bv)_i|).
\]
Its balanced singleton norm is at most \(\|u\|+O(\delta\|v\|)\). Apply the conditional upper side of (3) with these coefficients, and the global lower side with the original \(c,u,v\). The squared constant shift costs \(O(\delta^5\mathcal N(v)^2)\) after multiplication by \(d\), which explains the \(\delta/(Kq)\) factor. Every other cost is \(O(\delta)\) times the global norm. This proves (4). Fix \(\delta_0\) small enough that this comparison factor is below any required small absolute \(\epsilon\). The restriction to balanced polynomials in this comparison matters on an exact slice.

For the negative atom start by substituting \(X_i=0\). Using the outside size \(D\), make the remaining quadratic balanced on the full pair graph of the other \(p-1\) vertices. The functional with the factor \(1-X_i\) vanishes on all the outside slice multiples used in this step. Now the unnormalized square is \(\Psi(P^2)-d\Psi_i(P^2)\ge0\) by (4). The analogous substitutions for positive atoms were already justified.

## Linear edge localizers and interval transfer

Fix a progression \(e=\{i,j,k\}\), put \(g=2-\sum_{a\in e}X_a\), and discard every internal pair term from \(P\) in \(\Psi(gP^2)\), using \(gX_iX_j=0\) and its cyclic variants. Write \(P=P_0+\sum_{a\in e}X_aP_a\) as in the quintic construction. Here \(P_0\) can be made balanced on the outside vertices by subtracting multiples of the global slice equation; the internal terms this produces modify the affine \(P_a\). Next balance the singleton coefficients of each \(P_a\) by subtracting a scalar multiple of \(X_a(\sum X-D)\); internal pairs again disappear in the edge localizer. This use of the full size equality retains the unknown occupancies of the three edge vertices in the \(P_a\) terms.

For each affine \(H=c+u\cdot X\) balanced outside \(e\), \(\Psi_i(H^2)\asymp c^2+\delta\|u\|^2\) by (3), and
\[
       0\le \Psi_{ij}(H^2)\ll c^2+\delta\|u\|^2,\qquad
                \Psi_{ij}(f)=\Psi(X_iX_j f)/s .
\]
The lower bound is a positive conditional square. For the upper bound, the three forbidden third points can be removed from the singles linear combination. On all other points the conditional singleton means are \(h/s=O(\delta)\) except on boundedly many points, with errors \(O(\delta/p)\) there. The sum of the surviving singleton coefficients has size \(O(\|u\|)\), since the original coefficients sum to zero. In the pair matrix on surviving points, the common free \(Y_4/s\) baseline \(O(\delta^2)\) therefore contributes \(O(\delta^2\|u\|^2)\). The missing progressions or orbit equations contribute a bounded-degree graph of entries \(O(\delta^2)\), since for fixed \(i,j,a\) each determines \(b\). The \(O(\delta^2/p)\) errors in (1) have row sum \(O(\delta^2)\) even without further sparsity. The diagonal is \(O(\delta)\). These bounds and Cauchy–Schwarz for the constant cross give the stated estimate.

The \(P_0\) diagonal in the edge localizer is at least \((2-3\epsilon)\Psi(P_0^2)\) by (4). Each \(P_a\) diagonal is
\[
 d\Psi_a(P_a^2)-s\sum_{b\in e\setminus\{a\}}\Psi_{ab}(P_a^2)
                 \ \gg\ \delta(c_a^2+\delta\|u_a\|^2).
\]
As in the quintic proof, Cauchy–Schwarz inside the positive atom controls each mixed coefficient by
\(O(\sqrt{\epsilon\Psi(P_0^2)\delta(c_a^2+\delta\|u_a\|^2)})\), once for \(P_a\) and once for each \(X_bP_a\). The three mixed terms are absorbed for small \(\epsilon\). This proves the degree-five linear edge localizers.

The order-five Sherali–Adams assignment conditions can be included as well. Uniformly in the shape of each free support of size \(l\le5\), the moments lie between \(c\delta^l\) and \(C\delta^l\) for large \(p\), by (1) and the top formula. An assignment on at most five points with \(l\) fixed positives thus has mass at least \(c\delta^l-O(\delta^{l+1})\) by inclusion–exclusion; a forbidden positive set has zero mass. Conditional on an assignment on at most four points, a new point has inclusion probability \(O(\delta)<1/2\), unless the assignment has zero mass. If two points of a forbidden edge are present the last is forced absent. These facts give the assignment lifts of the edge inequalities. The exact size equalities apply directly to assignments of degree at most four.

For \([N]\), use the largest prime \(p\le N\) and set variables outside \([p]\) to zero. The prime number theorem gives \(p/N\to1\), so \(D=\lfloor\delta N\rfloor\) has the required cyclic density limit. All forbidden integer triples supported inside \([p]\) remain proper cyclic triples. For an edge using omitted labels its surviving linear inequality is a sum of single-vertex box inequalities or a positive constant. This transfers all the stated tests while keeping the exact specified size.
## Consequence for cyclic progression-count certificates

Applying this functional to the sum of all proper progression monomials gives zero. Thus a degree-five Putinar certificate using quadratic-square multipliers on the boxes \(X_i,1-X_i\) and on the two linear inequalities expressing prescribed size cannot give a strictly positive lower bound at every sufficiently large prime for any of these fixed small positive densities. The functional also respects Boolean identities if they are made available. In the Boolean model the optimum of the progression-count minimization is exactly zero at this level, since \(X_aX_bX_c=X_a(X_bX_c)^2\) after Boolean reduction and each atom localizer is positive. The nonpositive upper bound on the certified lower bound also applies to a relaxation without the Boolean equations. Sjöland describes these multipliers in Section 6, enlarging the monomial basis to degree two for his degree-five computation, and discusses its unknown larger-prime behavior in Section 9. [Sjöland, Sections 6 and 9, arXiv:1408.1063v3](https://arxiv.org/pdf/1408.1063v3)

[Independent derivation of the pinned comparison](QuinticSliceAudit.md) · [Finite shadow and matrix replay](check_fixed_quintic_example.py) · [All box and progression products](QuinticBoxProducts.md). The finite matrix test uses an illustrative orbit weight and reports a failing positive-pin eigenvalue at its higher test density. The theorem concerns sufficiently small fixed density and sufficiently large primes.
