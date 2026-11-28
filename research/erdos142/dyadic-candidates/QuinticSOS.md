# A consistent positive-density degree-five system for three-term progressions

There are absolute \(q>0\) and \(p_0\) such that for every prime \(p>p_0\) the following system has a Boolean pseudomoment functional through degree five on \(\mathbb F_p\). Its one-point marginals equal \(q\). It vanishes on every monomial containing a proper three-term progression. It tests all quadratic squares globally and also after fixing any one coordinate to **either** zero or one. In addition, every linear edge inequality \(2-X_a-X_b-X_c\ge0\) can be multiplied by the square of any quadratic polynomial. Thus the degree-five quadratic module with the Boolean box and linear edge inequalities has objective at least \(qN\) on every \([N]\). Exact cardinality is not imposed here.

A separate verification checks the five-vertex resonance and edge estimates. [Independent audit](QuinticSOSAudit.md)

The same fifth moments are used at all fixed points. The construction below extends the [degree-four incidence argument](global-quartic-sos.md).

## Symmetric moments and their controlling quadratic form

Write \(\sigma^2=q(1-q), z=q/(1-q), \eta=z^{3/2}, Z_j=(X_j-q)/\sigma\). For a quadruple \(Q\), put
\[
 U(Q)=K_{2,-1}(Q)+K_{1,1}(Q),\qquad
 K_{A,C}(x)=\tfrac18\sum_{\pi\in S_4}
 [Ax_{\pi1}+Cx_{\pi2}=Ax_{\pi3}+Cx_{\pi4}].
\]
The formula allows repeated arguments. Fix a large absolute number \(K\); \(q\) will be chosen sufficiently small after \(K\). A moment on a set \(S\) of at most five distinct points is zero if \(S\) contains a progression and otherwise equals
\[
 y_S=q^{|S|}\left(1+Kz\sum_{Q\in {S\choose4}} U(Q)\right).
\]
Repeated variables are reduced by \(X_j^2=X_j\). This defines a single functional \(\Phi\), including every allowed multiple of the cubic prohibition. All implicit constants below are absolute and we may assume \(Kz\le1\).

For a vector \(v\) on unordered pairs, put \(u_{ab}=v_{\{a,b\}}/2\) for distinct \(a,b\), zero on the diagonal. Define \(F_{A,C}(s)=\sum_{Aa+Cb=s}u_{ab}\), \(D=F_{1,-1}\), and
\[
 \mathcal N(v)^2=\|F_{2,-1}\|^2+\|F_{2,1}\|^2+
                         \|F_{1,1}\|^2+\|D\|^2.
\]
All norms are unnormalized Euclidean norms. As a matrix on pairs, \(U\) satisfies
\[
 \mathcal N(v)^2\le v^{\mathsf T}Uv\le 3\mathcal N(v)^2 .
\]
Indeed each orbit \(K_{A,C}\) gives the forms \(\|F_{A,C}\|^2+\|F_{A,-C}\|^2+\langle F_{A,-A},F_{C,-C}\rangle\). For \((1,1)\) the last two terms sum to \(2\|D\|^2\); the mixed difference term for \((2,-1)\) has absolute value at most \(\|D\|^2\). If \(B_{w,ab}\) tests whether \(w,a,b\) make a proper progression then \(Bv=F_{1/2,1/2}+2F_{2,-1}\), so \(\|Bv\|^2\le6\mathcal N(v)^2\).

In the basis \(1,Z_a,Z_aZ_b\), \(a<b\), the global constant is orthogonal to the other terms, singles have identity Gram matrix, and the singles–pairs block is \(-\eta B\). The pair block is \(I+K\eta^2 U+E\) with \(\|E\|\ll z+z^2+Kz^3\). For completeness, the diagonal correction and overlapping \(U\)-rows have bounded row sums before scaling: after an equality of two slots the fourth variable is determined by each orbit equation. The actual off-diagonal overlapping moments equal \(-z(1-z)\) on at most six neighboring pairs. For distinct pairs, a forbidden four-set with \(k\) progressions has centered fourth moment \((k-1)z^2\). Two different progression equations with fixed distinct first two points have at most one ordered solution for the last two. The same holds for a progression and a full-support orbit equation. Indeed each pair of original rows is independent; any combination canceling the two output slots then imposes equality of the inputs. These finitely many exceptional incidences bound all remaining row sums. Symmetry bounds operator norm by maximum absolute row sum.

It follows, by absorbing the singles–pairs term using Cauchy–Schwarz and then taking \(K\) large and \(q\) small, that for \(P=c+\sum u_aZ_a+\sum v_{ab}Z_aZ_b\),
\[
 \Phi(P^2)\ \ge c^2+\tfrac12\|u\|^2+\tfrac12\|v\|^2+
                         \tfrac12K\eta^2\mathcal N(v)^2. \tag{1}
\]
Vectors supported away from specified vertices are extended by zero.

## Fixing one variable to one

For \(i\) fixed write \(\Phi_i(f)=\Phi(X_i f)/q\) for polynomials in the other variables. The link graph has an edge \(a\sim b\) when \(i,a,b\) form a progression. Every vertex has at most three neighbors. Temporarily omit link pairs from the pair basis, so only \(a\not\sim b\) and \(a,b\ne i\) occur. In this basis the conditional constant is orthogonal to every singleton and every allowed \(Z_aZ_b\); the singles Gram is \(I-z A_i\), where \(A_i\) is the link adjacency matrix. Its spectrum is in \([1-3z,1+3z]\).

The conditional singles–pairs matrix and pair matrix in this basis satisfy
\[
 C_i=-\eta B+K\eta z\,U_i+R_i,\quad
 (U_i)_{w,ab}=U(i,w,a,b),\quad \|R_i\|\ll\eta(1+Kz),
 \tag{2}
\]
\[
 M_i=I+K\eta^2 U+E_i,\qquad
             \|E_i\|\ll z+z^2+Kz^3+Kz^2. \tag{3}
\]
The last \(Kz^2\) term is needed on overlapping pairs. In particular it tends to zero with \(q\) for fixed \(K\). Further, \(\|U_iv\|\ll\mathcal N(v)\) uniformly in \(i,p\). In each orbit summand, solve for \(w\): the two input coefficients, up to common scaling and interchange, have ratio \(1,-1,2,-2\) or their reciprocals. A translation and nonzero rescaling of the output do not change the norm of the resulting pushforward. There are only finitely many summands.

Here is a detailed support check for (2) and (3). For a subset \(J\) of the remaining coordinates let \(f(J)\) be the indicator that it contains neither an ordinary progression nor a link edge. Both are called forbidden edges in this paragraph. For a triple of distinct points the conditional centered moment is \(K\eta z U(i,J)\) if it is free, and \(\eta(l-1)\) if it is forbidden, with \(l\) the number of its link edges. In (2), relative to the base \(-\eta B\), an exceptional forbidden triple therefore either has two link edges incident at \(w\), or is an ordinary progression with at least one link edge. For fixed \(w\) each case allows boundedly many pairs; for fixed pair there are boundedly many \(w\). Subtracting the \(U_i\) term at forbidden or repeated triples also has bounded row and column sums. With fixed \(i,w\), a link fixes one pair coordinate and the orbit fixes the other. A progression row in \(w,a,b\) and a full orbit row in \(i,w,a,b\) are independent and a dependence after dropping \(i,w\) would force \(i=w\). A repeated slot \(w=a\) or \(b\) leaves one undetermined variable with nonzero orbit coefficient. With \(a,b\) fixed, every orbit equation fixes \(w\). This proves (2).

For four distinct remaining points \(J=(a,b,c,d)\), with both ordered pair slots allowed, center the four variables by inclusion–exclusion. The independent-size part is
\[
 z^2\sum_{S\subset J}(-1)^{4-|S|} f(S).
\]
It vanishes unless the union of forbidden edges covers \(J\), by expansion of \(\prod_e(1-1_{e\subseteq S})\). When an ordinary triple is present, some second edge must cover its missing point. Two ordinary edges give boundedly many solutions in \(c,d\) by the zero-sum argument above; a link edge fixes one of \(c,d\), and the ordinary triple must then involve the other. If only link edges are present they lie in the bipartite graph between \(\{a,b\}\) and \(\{c,d\}\); in order to cover the four vertices they must include two disjoint links. These fix both outputs. Thus, per fixed input pair, only boundedly many columns contribute.

The interaction part after subtracting \(Kz^3 U(J)\) is exactly \(Kz^3\) times
\[
 (f(J)-1)U(J)+
   \sum_{R\in {J\choose3}}\bigl(f(J)-f(R)\bigr)U(i,R).
\]
For the first term a cross link fixes an output, and the full orbit \(U(J)\) fixes the other. An ordinary progression together with \(U(J)\) gives the earlier independent row pair. For a summand on \(R\), the triple \(R\) must be free and some forbidden edge uses the omitted point. If the omitted point is an output, the orbit fixes the other output and the edge then fixes the omitted one. If the omitted point is an input, say \(b\), the only case in which one output is not immediately fixed by the forbidden edge is an ordinary progression on \(b,c,d\). Solve its equation together with an orbit equation on \(i,a,c,d\). If the coefficients of \(c,d\) are independent, there is at most one solution. If they are proportional, they are either equal, or in the ratio \(-2\) in some order. Equal coefficients occur only in the \((1,1,-1,-1)\) orbit; elimination gives \(2b=i+a\). In the skew case they are, up to sign, \(1,-2\), and the remaining orbit coefficients are \(-1,2\); elimination gives \(b=2i-a\) or \(b=2a-i\). Each conclusion forbids the input pair. These elementary ratio comparisons are over all sufficiently large primes (for example \(p>128\)). This proves uniform sparse support for all distinct-pair errors.

For repeated indices the allowed-pair diagonal is one, and at the overlap \(ab,ad\) use \(Z_a^2=1+\gamma Z_a\), \(\gamma=(1-2q)/\sigma\). The first term \(\Phi_i(Z_bZ_d)\) is nonzero only for a link. The conditional triple term has bounded support for fixed \(a,b\), coming from a link \(b\sim d\), an ordinary progression, or a fourth orbit equation on \(i,a,b,d\). Its size after multiplication by \(\gamma\) is \(O(z+Kz^2)\). The overlapping orbit entries being subtracted have bounded support as before. Each matrix here is symmetric, so the maximum absolute row sum proves (3).

Equations (2)–(3), \(\|Bv\|^2\le6\mathcal N(v)^2\) and \(Kz\le1\) show that \(C_i\) has norm in a direction \(v\) at most \(C\eta(\mathcal N(v)+\|v\|)\), for an absolute \(C\). Take \(K\) sufficiently large relative to \(C\) and then \(q\) sufficiently small. The positive pair term \(K\eta^2\mathcal N(v)^2\) and the two identity diagonals absorb the cross term. Thus \(\Phi_i\) is positive on all the quadratic squares in this basis, and also
\[
 \Phi_i(P^2)\le c^2+C'\bigl(\|u\|^2+\|v\|^2+
                                  K\eta^2\mathcal N(v)^2\bigr) \tag{4}
\]
with an absolute \(C'\). On a link, \(X_aX_b=0\) under \(\Phi_i\) through degree four. Every quadratic is therefore represented in the allowed-pair basis by replacing \(Z_aZ_b\) with \(-\sqrt z(Z_a+Z_b)-z\). The replacement preserves its squared expectation by the truncated progression equations.

## Fixing a variable to zero, and a concentration bound

Let \(P\) be any quadratic independent of \(X_i\), represented in the full pair basis by \(c,u,v\). After the replacement above its conditional constant is \(c'=c-z(Bv)_i\), and its singleton coefficients satisfy \(\|u'\|\le\|u\|+C\sqrt z\|v\|\), by bounded link degree. The new pair vector is \(v'=P_iv\), deleting link pairs. It satisfies
\[
 \mathcal N(P_i v)\ll \mathcal N(v)+\|v\|. \tag{5}
\]
Indeed on each of the three oriented link lines \(b-i=t(a-i)\) with \(t=-1,2,1/2\), the map \(Aa+Cb\) is injective when \(A+Ct\ne0\), and its contribution to the norm is \(O(\|v\|)\). In the resonant case the whole fiber \(Aa+Cb=(A+C)i\) is deleted, which may only decrease the norm on that output. Off that output only the preceding injective errors remain. This applies to all four maps defining \(\mathcal N\).

It follows from (1), (4), (5), \(Kz\le1\), and \(qz^2\le\eta^2\) that
\[
             q\Phi_i(P^2)\le C_1(q+1/K)\Phi(P^2) \tag{6}
\]
with an absolute \(C_1\). In detail, \(q(c')^2\le 2q c^2+2\eta^2\|Bv\|^2\); the second term costs \(O(1/K)\) times (1). All other terms in \(q\) times (4) cost \(O(q)\) times (1). Given any small absolute \(\epsilon>0\), choose \(K\) and then \(q\) to make the factor in (6) at most \(\epsilon\). Positivity after conditioning to \(X_i=0\) follows since the unnormalized square is \(\Phi(P^2)-q\Phi_i(P^2)\). For polynomials involving \(X_i\), substitute its specified zero or one first, using the Boolean equations. This proves both atom localizers through degree five.

## The linear edge inequalities

Let \(e=\{i,j,k\}\) be a progression and \(g=2-X_i-X_j-X_k\). In the Boolean quotient \(g X_iX_j=-X_iX_jX_k=0\) and likewise for the two other pairs, through every required product. Consequently in \(\Phi(gP^2)\) one can write
\[
                  P=P_0+\sum_{i\in e}X_iP_i,
\]
where \(P_0\) is quadratic and the \(P_i\) affine-linear, all in variables outside \(e\). Pair products between different \(X_iP_i\) disappear. The \(P_0^2\) term is at least \((2-3\epsilon)\Phi(P_0^2)\) by (6).

For any two distinct points \(i,j\), write \(\Phi_{ij}(f)=\Phi(X_iX_j f)/q^2\). For affine-linear \(H\) in other variables, let \(|H|\) denote the Euclidean norm of its coefficients in the basis \(1,Z_s\). Uniformly in \(i,j,p\),
\[
                   0\le\Phi_{ij}(H^2)\le C_2 |H|^2,\qquad
                   \Phi_i(H^2)\asymp |H|^2. \tag{7}
\]
Positivity in the first inequality follows from \(\Phi_i((X_j H)^2)\ge0\). For the upper bound, there are only three forbidden third points on which \(X_s=0\) and hence \(Z_s=-\sqrt z\). Remove those variables, shifting the constant by \(O(\sqrt z|H|)\). The others have mean \(q\) in the \(X_s\) coordinates and standardized variance one. Their distinct standardized covariance is \(-z\) if \(i,j,s,t\) includes an AP, and \(Kz^2 U(i,j,s,t)\) otherwise. For fixed surviving \(s\), at most nine \(t\)'s can complete a progression with a pair of \(i,j,s\) and every orbit equation fixes \(t\). This bounds the operator norm uniformly using \(Kz\le1\). The last claim in (7) follows from the singleton conditional matrix already computed.

The coefficient of \(P_i^2\) in the edge localizer is
\[
 q\Phi_i(P_i^2)-q^2\sum_{j\in e\setminus\{i\}}\Phi_{ij}(P_i^2)
                        \ge \tfrac12 q|P_i|^2
\]
for small \(q\). Its cross with \(P_0\), before the factor two, is
\[
 q\Phi_i(P_0P_i)-\sum_{j\in e\setminus\{i\}}q\Phi_i(P_0X_j P_i).
\]
Cauchy–Schwarz for the proved conditional quadratic-square matrix, (6), and (7) bound its absolute value by \(C_3\sqrt{\epsilon\,\Phi(P_0^2)\,q|P_i|^2}\). In the terms with \(X_j\), use \((X_jP_i)^2=X_jP_i^2\) and the two-point estimate. Taking \(\epsilon\) small absorbs all three cross terms in the positive diagonals, proving the linear edge localizer.

All raw moments on free supports are between \(q^{|S|}\) and \(Cq^{|S|}\) for absolute \(C\) when \(Kz\le1\). On each bag of at most five points inclusion–exclusion therefore makes every assignment with a free positive support have mass at least \(q^{|S|}(1-O(q))\), and an incompatible positive support has zero mass. The laws agree by the common moments. Conditional on any positive-probability assignment on at most four points, another point has inclusion probability \(O(q)<1/2\); if two vertices of a forbidden edge are already present its third is absent. Thus the ordinary order-five Sherali–Adams edge cuts hold also.

Finally, for any \(N\) use \(p>\max(128,2N)\) sufficiently large and restrict the variables to \([N]\). All degree-five moment and localizing conditions restrict to that interval, and its objective is \(qN\).
## Adding a density lower bound to the degree-five refutation system

There are absolute \(q,c>0\) for which the system can also include \(\sum_{i=1}^N X_i\ge cqN\) multiplied by every quadratic square. It suffices to work with the preceding functional for all sufficiently large \(N\). We record estimates that also give the elementary small-\(N\) bridge.

Write \(\mathcal L(P)=(c_0,u,v,\sqrt K\eta F_{2,-1}v,\sqrt K\eta F_{2,1}v,\sqrt K\eta F_{1,1}v,\sqrt K\eta Dv)\), where \(c_0,u,v\) are its centered coefficients. The proof of (1) gives \(\Phi(P^2)\ll\|\mathcal L(P)\|^2\) as well. Equations (2)–(3), with a factor of two reserved in the choice of \(K\), give
\[
 \Phi_i(P_i^2)\gg\|\mathcal L(P_i)\|^2
\]
for every quadratic \(P_i\) reduced to the allowed conditional pair basis. Both comparison constants are absolute when \(K\) is large enough and \(q\) small enough as chosen above. Work in a prime \(p>2N\), extend coefficients on \([N]\) by zero, and take roots \(i\in[N]\). Let \(P_i\) be \(P\) after setting \(Z_i=1/\sqrt z\), replacing link-pair variables as above, and extending omitted coefficients by zero. Then \(\Phi[X_iP^2]=q\Phi_i(P_i^2)\).

For \(a,b\in[N]\), let \(m_{ab}\le3\) count their interval progression completions. Directly averaging the reduced coefficient triples over the \(N\) roots gives
\[
 \begin{split}
 \bar c&=c_0+\frac{\sum_i u_i}{N\sqrt z}
                 -\frac zN\sum_{i\le N}(Bv)_i,\\
 \bar u_a&=(1-1/N)u_a+
  \frac1{N\sqrt z}\sum_{b\ne a}v_{ab}
  -\frac{\sqrt z}{N}\sum_{b\ne a}m_{ab}v_{ab},\\
 \bar v_{ab}&=(1-(2+m_{ab})/N)v_{ab}.
 \end{split}
\]
Here \(v_{ab}\) denotes the unordered coefficient in the two sums in the middle formula. The first line follows from the two shifts in the constant; the second accounts separately for terms containing the pinned vertex and for removed links.

Cauchy–Schwarz therefore bounds \(|\bar c-c_0|\) by
\(\|u\|/\sqrt{zN}+\sqrt6z\mathcal N(v)/\sqrt N\),
and \(\|\bar u-u\|\) by
\(\|u\|/N+C\|v\|/\sqrt{zN}\).
Also \(\|\bar v-v\|\le5\|v\|/N\). On coefficients supported on \([N]\) each of the four maps has at most \(N\) ordered input slots per fiber. Consequently \(\mathcal N(\bar v-v)\le C\|v\|/\sqrt N\). Since \(K\ge1\), \(Kz\le1\), these imply
\[
 \left\|\frac1N\sum_{i\le N}\mathcal L(P_i)-\mathcal L(P)\right\|
                \le \frac C{\sqrt{zN}}\|\mathcal L(P)\|.
\]
Use \(N\ge C'/q\) with sufficiently large absolute \(C'\). Jensen's inequality for the squared Euclidean norm yields \(\sum_{i\le N}\Phi[X_iP^2]\gg qN\Phi(P^2)\), as asserted. Each order-five Sherali–Adams lift of this cardinality lower bound also holds for such \(N\). Conditional on an assignment on at most four fixed vertices, any new coordinate has conditional inclusion probability exactly \(q\) except at \(O(1)\) points completing a progression with two fixed vertices, satisfying an orbit equation with three, or already fixed. This follows from the common raw formula followed by inclusion–exclusion.

For \(N<C'/q\), a greedily chosen maximal progression-free subset has \(m\gg\sqrt N\) points, since \(m+3{m\choose2}\ge N\). On choosing \(q\) sufficiently small compared with absolute \(C'\), this gives \(m\ge cqN\) throughout the remaining range. The actual point-mass distribution on such a set satisfies all constraints. The objective-only construction continues to have uniform marginals \(q\) for every \(N\).
## One explicit density for the objective and linear edge localizers

For readers wishing to avoid nested asymptotic choices, \(K=2^{20}\) and \(q=2^{-100}\) work in the preceding proof. Here are conservative constants for checking this claim.

* The operator norm of \(U_i\) in (2) is at most \(6\mathcal N(v)\) in direction \(v\): its 48 evaluations have coefficient \(1/8\) each. With \(Kz\le1/6\) this contributes at most \(\eta\mathcal N(v)\) to the cross block.
* In (2), \(\|R_i\|\le 2^{16}\eta(1+Kz)\). For the unweighted forbidden triples, fixing \(w\) gives at most \(3^2+2\cdot3^2\) ordered input choices from two links or a link and a progression; fixing the input pair gives at most nine \(w\)'s. For the omitted \(U_i\) entries, for each orbit equation there are at most two repeats, six root-link choices fixing one input, and three ordinary progression equations. The direct independent-row argument bounds the last case by one solution per choice; for a fixed input the orbit already fixes \(w\). These counts, even using the maximum orbit value 6 on each incidence, suffice by the row/column norm bound.
* The global and conditional pair-block errors have norms at most \(2^{16}(z+z^2+Kz^2+Kz^3)\). In the distinct case use at most \(24^2\) pairs of forbidden rows for the constant part, of magnitude at most \(16z^2\) at each solution. For the orbit part there are at most \(5\cdot48\cdot24\) summands per input row, each of magnitude \(Kz^3/8\); the five counts are the direct four-set term and its four omitted vertices. The resonance calculation excludes every singular system with admissible inputs. For the overlap case each of the two choices of shared index leaves at most three progression completions, three links, or 48 positive orbit equations determining its other vertex; its magnitude before subtracting the overlapping tensor is at most \(3z+6Kz^2\). The subtracted orbit on overlaps is supported on at most \(2\cdot48+1\) entries of size at most \(6Kz^3\). These bounds justify the displayed constant without using a machine enumeration.

The pair errors are then below \(1/8\) and the cross remainder below \(1/64\). The cross norm is at most \(4\eta\mathcal N(v)+\|v\|/64\). In a quadratic form absorb its first term with \(\|u\|^2/4+64\eta^2\mathcal N(v)^2\), its second with \((\|u\|^2+\|v\|^2)/64\). This gives the lower comparisons with coefficients \(1/2,1/2,K/2\) and the three upper coefficients \(2,2,4K\) in (4). Under link deletion \(\mathcal N(P_i v)^2\le2\mathcal N(v)^2+72\|v\|^2\), since the nonresonant error for each of four projections is at most \(3\|v\|\). Also \(\|u'\|^2\le2\|u\|^2+12z\|v\|^2\). Thus the factor in (6) is at most
\[
 \max\{2q,\ 8q,\ q(48z+4+576K\eta^2),\ 24/K+16q\}<1/1000 .
\]
At these parameters (7) holds with \(C_2=2\) by its row count and the constant shift of at most \(\sqrt{3z}\|u\|\). The scalar bound for each cross coefficient in the edge proof is at most \(2\sqrt{\epsilon\Phi(P_0^2)q}\,|P_i|\), and \(\epsilon=1/1000\) suffices. These explicit parameters concern the objective and all degree-five box/edge localizers; the additional cardinality lower bound above uses its own smaller absolute factor \(c\).

The [exact rational resonance check](check_quintic_resonance.py) independently enumerates all parallel coefficient pairs. The [finite raw-moment test](check_quintic_sos.py) constructs the four Gram/localizing matrices directly at three small primes for illustrative parameters, using floating-point eigensolvers. It is separate from the all-primes proof.
