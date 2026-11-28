# Degree-four Boolean SOS for three-term progressions admits density 1/8

This is an independent audit and quantitative supplement to the [moment construction](global-quartic-sos.md). For every \(N\), the usual degree-four Boolean SOS relaxation of the maximum size of a three-term-progression-free subset of \([N]\) has objective at least \(N/8\). The hyperedge equations are \(X_aX_bX_c=0\) for distinct progression points, together with their degree-at-most-four multiples. No cardinality constraint prescribing \(\sum_i X_i\) is imposed.

## The Schur complement

In \(\mathbb F_p\), \(p>3\), the construction uses mean \(q\), variance \(\sigma^2=q(1-q)\), standardized \(Z_i=(X_i-q)/\sigma\), and \(z=q/(1-q)\). In the basis \(1,Z_i,Z_iZ_j\) with \(i<j\), the constant is orthogonal to all other entries; the singletons have Gram matrix \(I\). The block between singles and pairs is \(-z^{3/2} B\), where \(B_{w,ab}\) tests whether \(w\) completes \(\{a,b\}\) to a proper progression. For a quadruple of distinct indices containing \(k\ge1\) progressions, the forced centered fourth moment is \((k-1)z^2\). In fact the raw fourth moment vanishes, the sum of its four raw triple moments is \((4-k)q^3\), all six pair moments are \(q^2\), and its singleton sum is \(4q\). For overlapping pairs the relation \(Z_i^2=1+(1-2q)Z_i/\sigma\) gives \(-z(1-z)\) if their union is a progression and zero otherwise. The diagonal pair moment is one.

Use the symmetric kernel
\[
 T(i,j,k,l)=\tfrac38\sum_{\pi\in S_4}
       \bigl(2[2x_{\pi1}-x_{\pi2}=2x_{\pi3}-x_{\pi4}]
                    +[x_{\pi1}+x_{\pi2}=x_{\pi3}+x_{\pi4}]\bigr).
\]
The free fourth moment on each progression-free quadruple equals \(z^3T\). This leaves the Schur complement
\[
 I+E+z^3(T-B^{\mathsf T}B).
\]
For a real vector on unordered pairs write \(u_{ij}=v_{\{i,j\}}/2\) for \(i\ne j\), and zero on the diagonal. Push forward \(u\) by \(Ai+bj=t\) to \(F_{A,b}(t)\); put \(D_A=F_{A,-A}\). The orbit with coefficients \(A,b,-A,-b\), divided by eight, has quadratic form
\[
 \|F_{A,b}\|^2+\|F_{A,-b}\|^2+\langle D_A,D_b\rangle .
\]
There are three ways to pair the four coefficient slots and eight reorderings for each. Symmetry of \(u\) makes \(D_b\) an even function. In particular \(\|D_2\|=\|D_{-1}\|=\|D_1\|\). Combining the two orbits bounds \(v^{\mathsf T}T v\) below by \(3(2\|F_{2,-1}\|^2+\|F_{1,1}\|^2)\). This dominates \(\|Bv\|^2=\|2F_{2,-1}+F_{1/2,1/2}\|^2\) by weighted Cauchy–Schwarz and permutation of the argument of \(F_{1,1}\). Thus \(I+E\) suffices.

## A count valid at every prime \(p>3\)

The absolute row sum of \(E\) is at most
\[
 6z(1-z)+33z^2+216z^3 \qquad(0<z<1).
\]
A fixed pair belongs to three progression triples, giving six overlapping neighbors. To bound the forced \(z^2\) contribution, use \((k-1)_+\le {k\choose2}\). There are twelve possible distinct progression equations on four labeled slots. For each two distinct equations, fixing distinct \(a,b\) leaves at most one solution for ordered \(c,d\). Indeed the rows are independent; a nonzero combination vanishing on the last two slots has the form \(s(a-b)=0\), which is impossible. Different midpoints of a common triple give independent equations since \(p>3\). Divide the resulting 66 by two for unordered \(c,d\). The \(z^3 T\) subtraction on exceptional quadruples is bounded by combining each orbit term with each of twelve progression rows or four interpair collisions. Either row is independent of the orbit row, which has all four coefficients nonzero. The total orbit coefficient is 27, yielding \((12+4)27/2=216\). At \(q=1/12\) the row bound is \(1239/1331<1\), giving a short proof without enumeration.

## A finite row calculation for \(q=1/8\)

Affine invariance reduces each row to the pair \(\{0,1\}\). Let \(A\) be the symmetric zero-diagonal adjacency matrix on unordered pairs, with adjacent pairs sharing one point and completing an arithmetic progression. Write the row entry of \(E\) as \(e_1z+e_2z^2+e_3z^3\). The following are all signatures with at least one nonzero component for primes \(p>128\).

| \(e_1\) | \(e_2\) | \(e_3\) | \(A\) | \(A^2\) | multiplicity |
|---:|---:|---:|---:|---:|---:|
| −1 | 1 | −3 | 1 | 1 | 6 |
| 0 | 0 | −12 | 0 | 6 | 1 |
| 0 | 0 | −3 | 0 | 2 | 4 |
| 0 | 0 | −3/2 | 0 | 0 | 24 |
| 0 | 0 | 0 | 0 | 1 | 4 |
| 0 | 1 | −3 | 0 | 0 | 2 |
| 0 | 1 | −3 | 0 | 1 | 4 |
| 0 | 1 | −3/2 | 0 | 0 | 4 |
| 0 | 1 | −3/2 | 0 | 1 | 8 |

The [exact standard-library verifier](quartic_sos_audit.py) computes the table as follows. Record the rows given by permutations of \((1,1,-2,0)\), of \((2,-1,-2,1)\), of \((1,1,-1,-1)\) and the four interpair equalities. For the last pair \(c,d\), solve each possible pair of relevant equations: two progression equations, an orbit equation together with a progression or collision, or a collision and progression. Add the diagonal explicitly. The cases above show that all nonzero entries of \(E\) occur in this list. To count \(A^2\), twice take the unordered pairs obtained by joining either current point to a member of \(\{(a+b)/2,\,2a-b,\,2b-a\}\). For rational data the three completion points are distinct. Every coordinate in the two-step list from \(\{0,1\}\) is a fraction with numerator and denominator at most eight in absolute value. In the equation lists, all two-by-two determinants, including the Cramer numerators with \(a=0,b=1\), have absolute value at most eight. A nonzero dependent residual cannot disappear mod \(p>128\); equivalently one can use independence of the original zero-sum rows followed by this minor bound. Each other row on such a candidate has numerator of absolute value at most 48 after using its common denominator. Two different candidate coordinates remain different modulo \(p>128\), since the difference numerator has absolute value at most 128. The enumeration therefore certifies every sufficiently large prime with this explicit threshold.

At \(q=1/8\), \(z=1/7\). Put \(g=z(1-z)\), \(b=2z^2/3\). Completing the square for the real symmetric matrix \(A\) gives
\[
 I-gA+bA^2\succeq \bigl(1-g^2/(4b)\bigr)I=(71/98)I.
\]
Substitution in the table gives the maximum absolute row sum of \(E+gA-bA^2\) as \(688/1029\). The Schur complement thus dominates \((115/2058)I\). This proves positivity for all quadratic squares and hence all degree-four sums of squares. Squarefree reduction defines a degree-four functional on all polynomials, enforcing every Boolean relation through degree four. Multiplication of each cubic progression equation by a constant or any variable gives a zero raw moment by construction.

For every interval length \(N\), choose a prime \(p>\max(128,2N)\) and restrict the functional to variables labeled by \([N]\). Each ordinary progression remains a proper cyclic progression; the stronger choice \(p>2N\) also prevents extra modular progressions on the labels. Restriction preserves positivity of every square. The expected size is \(qN=N/8\).

## Linear edge inequalities and four-variable local laws

The same \(q=1/8\) functional is positive on the additional degree-four localizers \((2-\sum_{i\in e}X_i)\ell^2\) for every progression \(e\) and affine-linear \(\ell\). In the basis \(1,Z_u\) the localizing matrix has diagonal \(2-3q\) at the constant and at \(u\notin e\), and \(1-q\) at \(u\in e\). The constant–singleton entries are \(-\sigma\) on \(e\) and zero off \(e\). For \(u\ne v\), the remaining off-diagonal entries are \(q^2/(1-q)\) times the number of third vertices in \(e\) completing \(u,v\). At most nine are counted on each singleton row, since each of three fixed third vertices has at most three choices of partner with \(u\). Thus the constant row has off-diagonal sum \(3\sqrt7/8<13/8\), and every singleton row has off-diagonal sum at most \(\sqrt7/8+9/56<7/8\). The matrix is positive definite. Boolean box localizers follow from \(X_i\ell^2=(X_i\ell)^2\) and its complement after reduction.

All assignments on four distinct coordinates have nonnegative probability. The upper bound \(T\le12\) holds on distinct indices: in the first orbit, for each ordered choice of its first two indices at most one of the two orders for the remaining indices can satisfy the equation, since \(p>3\). The second orbit has at most one equal opposite-pair sum, with eight orders. Thus a progression-free raw fourth moment is bounded by \(q^4(1+12z)=(19/56)q^3\), and every forced fourth moment vanishes. Direct inclusion–exclusion yields nonnegative probabilities for three specified positives (a forbidden triple forces both relevant moments to vanish), for two positives by \(q^2-2q^3>0\), for one positive by \(q-3q^2-q^3>0\), and for zero positives by \(1-4q-4q^3>0\). These local distributions agree on overlap.

They also satisfy every order-four Sherali–Adams lift of a linear edge inequality, obtained by multiplication by an assignment indicator on up to three coordinates. Given an assignment of positive probability with three positive coordinates, any further point has conditional probability at most \(19/56<1/2\). With \(k\le2\) positive coordinates, the assignment has probability at least \(q^k(1-3q)\) by the union bound and the joint probability of including one further point is at most \(q^{k+1}\). Thus the conditional probability of a new point is at most \(q/(1-3q)=1/5\). In either case, if at most one vertex of the edge was already specified positive, its conditional expected occupancy is at most two. If two were specified positive, the third is forced absent. Three specified positives on an edge have zero probability.
## Refuting a prescribed lower bound on cardinality

A stronger formulation adds the inequality \(L=\sum_{i=1}^N X_i-N/12\ge0\) to the model and asks for a degree-four SOS refutation. This model also remains feasible for every \(N\). For \(N\ge310\) retain \(q=1/8\). The matrix for \(\mathbb E[L\ell^2]\) has constant diagonal \(N/24\), constant–singleton entries all \(\sigma\), and singleton diagonal \(N/24+3/4\). For distinct \(u,v\), its entry is \(-m_{uv}/56\), where \(m_{uv}\) is the number of interval points completing \(u,v\) to a progression. The prime embedding avoids modular wrap. Each row has \(\sum_{v\ne u}m_{uv}\le2(N-1)\): the number of progressions through \(u\) is the sum of \(\min(u-1,N-u)\), \(\lfloor(u-1)/2\rfloor\), and \(\lfloor(N-u)/2\rfloor\), and each one supplies two partners. On taking the Schur complement, the all-ones correction has operator norm \(24\sigma^2=21/8\). A lower bound for the smallest eigenvalue of the complement is therefore
\[
 \frac N{24}+\frac34-\frac{2(N-1)}{56}-\frac{21}{8}
     =\frac{N}{168}-\frac{103}{56}>0
 \qquad(N\ge310).
\]
For \(N\le729\), take the 64 residues modulo \(3^6\) having only digits zero and one in base three. They contain no nonconstant modular three-term progression: reduction modulo three forces the three least significant digits to agree, and division by three gives the same condition on the remaining digits. An average translate meets \([N]\) in \(64N/729>N/12\) points, so some translate supplies an actual feasible set. This suffices for the model imposing the cardinality lower bound. The earlier objective claim of \(N/8\) uses the original pseudodistribution for all \(N\).

The order-four Sherali–Adams lifts of this cardinality inequality also hold. Conditional on an assignment on at most three coordinates with positive probability, all but at most \(3+9+30=42\) coordinates have conditional mean exactly \(q\). Indeed exclude the prescribed coordinates, at most nine points completing any pair of them to a progression, and at most thirty more solving a fourth-order orbit equation with the prescribed triple (there are at most 24 and six distinct coefficient rows in the two orbits). For any other coordinate \(v\), each raw moment of the chosen coordinates together with \(v\) equals \(q\) times the corresponding previous raw moment. This includes the case of an already forbidden triple, for which both are zero. Inclusion–exclusion gives the same identity for assignment indicators. For \(N\ge310\), \(q(N-42)\ge N/12\). Small intervals are covered by the actual sets above.
