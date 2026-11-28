# Simultaneous three-point linear patterns in degree four

Let \(V\) be any finite vector space over a finite field, and let \(\Lambda\) be a set of \(m\ge1\) field elements closed under the maps \(\lambda\mapsto1-\lambda\) and \(\lambda\mapsto1/\lambda\), with \(0,1\notin\Lambda\). For every pair \(a\ne b\), forbid the triples \(\{a,b,\lambda a+(1-\lambda)b\}\) for all \(\lambda\in\Lambda\). The closure conditions ensure that the list of completions is the same hypergraph whichever two elements of a forbidden triple are taken as the input. They are satisfied after adjoining the finitely many permutations of the roles in any finite collection of nondegenerate three-point patterns.

There exists a degree-four Boolean pseudoexpectation with all vertex marginals \(q=1/(100(m+1)^2)\) and all forbidden cubic monomials and their linear multiples equal to zero. The same statement holds on every integer interval for any fixed finite collection of translation-invariant homogeneous three-variable linear equations with nonzero coefficients. Reduce modulo a sufficiently large prime retaining those nonzero coefficients and embedding the interval, then restrict the witness. For the cap-set hypergraph on \(\mathbb F_3^n\) the completion set is the singleton \(\{2\}\).

## Proof

Use the notation and the centered moments of `global-quartic-sos.md`, replacing “progression” with “forbidden triple”. Write \(B_{w,ab}=1\) when \(w\) completes \(a,b\), and let \(F_{A,C}\), \(D_A\), and \(K_{A,C}\) have the definitions given there. Set
\[
 T=m\sum_{\lambda\in\Lambda}K_{\lambda,1-\lambda}+(m^2/2)K_{1,1}.
\]
For \(u_{ab}=u_{ba}=v_{\{a,b\}}/2\), pair reversal permutes \(\Lambda\). The \(m\) completions of any distinct pair are distinct, since multiplication by a nonzero field scalar is injective. Therefore
\[
 Bv=\sum_{\lambda\in\Lambda}F_{\lambda,1-\lambda},\qquad
 \|Bv\|_2^2\le m\sum_{\lambda\in\Lambda}\|F_{\lambda,1-\lambda}\|_2^2.
\]
The signed-coefficient partition identity for \(K_{A,C}\) is valid over \(V\) itself. Each such quadratic form is at least \(\|F_{A,C}\|_2^2-\|D_1\|_2^2\), and \(K_{1,1}\) contributes \(\|F_{1,1}\|_2^2+2\|D_1\|_2^2\). The displayed choice gives \(T\succeq B^\mathsf TB\), including in characteristic two where the two signs agree.

For the perturbation estimate let \(\tau=q/(1-q)\). There are at most \(r=4m\) labeled forbidden triple forms on any four labeled vertices: choose the omitted coordinate and then use any prescribed ordering of the retained three coordinates to test the \(m\) slopes. The weights of the full-support four-variable forms in \(T\) total \(W=9m^2/2\), because each kernel has total weight \(24/8=3\). The row-sum estimate from the single-pattern proof gives
\[
 \|E\|_{\rm op}\le 2m\tau(1-\tau) +\tfrac12 {r\choose 2}\tau^2
                   +\tfrac12(r+4)W\tau^3.
\]
Pairs sharing a vertex give the first term. For the second term, each pair of forbidden triples on different supports gives two independent relation rows. Given distinct input vectors \(a,b\), elimination of the two output variables either determines them or implies \(a=b\). For the same reason a full-support four-variable form meets any forbidden triple form in at most one ordered output pair. The four ways of sharing an index contribute at most four more ordered pairs per form, giving the third term. The factors \(1/2\) identify the two orders of the distinct output vectors. These arguments only use invertibility of nonzero scalars.

For the stated \(q\), \(\tau\le 1/(99(m+1)^2)\), and the three terms are bounded above by \(2/99\), \(4/99^2\) and \(9/99^3\), respectively. Their sum is less than one. The quadratic Schur complement is strictly positive as before, proving the claim.
