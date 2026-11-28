# A positive-density degree-four pseudoexpectation for progression-free sets

For every prime \(p>3\), there is a real Boolean degree-four pseudoexpectation on the coordinates of \(\mathbb F_p\) with all one-point marginals \(q=1/12\), all distinct pairs independent, and zero moments on every monomial containing a nonconstant three-term progression. In particular, for every \(N\), the degree-four SOS maximization of \(\sum_{i=1}^N X_i\) subject to \(X_i^2=X_i\) and \(X_iX_jX_k=0\) for each integer progression has value at least \(N/12\). Restrict a witness for a prime \(p>\max(N,3)\) to the interval. All polynomials and their products in this statement have total degree at most four before Boolean reduction. The conclusion concerns the SOS objective. A prescribed-cardinality equality with all its multipliers would impose additional constraints.

## Definition of the moments

Work in the real Boolean quotient, where every squarefree monomial of degree at most four specifies one moment. Set \(y_\emptyset=1\), \(y_i=q\), \(y_{ij}=q^2\) for distinct points. Set \(y_{ijk}=0\) on progressions and \(y_{ijk}=q^3\) on other triples of distinct points. Put
\[
\sigma^2=q(1-q),\quad Z_i=(X_i-q)/\sigma,\quad \tau=q/(1-q),\quad \eta=\tau^{3/2}.
\]
For four distinct points containing a progression set \(y_{ijkl}=0\). Otherwise specify their fourth moment uniquely by
\[
\widetilde{\mathbb E} Z_i Z_j Z_k Z_l=\eta^2 T(i,j,k,l),\qquad
T=3(2K_{2,-1}+K_{1,1}),
\]
where the symmetric tensor is
\[
K_{A,C}(x_1,x_2,x_3,x_4)=\tfrac18\sum_{\pi\in S_4}
  1_{Ax_{\pi(1)}+Cx_{\pi(2)}=Ax_{\pi(3)}+Cx_{\pi(4)}}.
\]
The equations inside the indicators are in \(\mathbb F_p\). The tensors are real and are defined also at repeated indices. All nonzero weights in the defining sum for \(T\) are positive and sum to 27. On allowed four-sets the raw moment is \(q^4+\sigma^4\eta^2T\). The raw zero constraints give the full degree-four truncated progression ideal, including every linear multiple of each cubic prohibition.

## Domination of the incidence Gram matrix

Index columns by unordered pairs \(\{a,b\}\) of distinct points. Set \(B_{w,ab}=1\) if \(a,b,w\) make a three-point progression and 0 otherwise. We claim that the pair matrix \(T_{ab,cd}=T(a,b,c,d)\) satisfies \(T\succeq B^{\mathsf T}B\).

Fix a real pair vector \(v\), put \(u_{ab}=u_{ba}=v_{\{a,b\}}/2\) for \(a\ne b\), and set \(u_{aa}=0\). Define the real functions
\[
F_{A,C}(s)=\sum_{Aa+Cb=s}u_{ab},\qquad D_A(s)=\sum_{A(a-b)=s}u_{ab}.
\]
Every \(D_A\) for \(A\ne0\) is even and is a permutation of \(D_1\). Expanding the 24 summands, grouped in three classes of eight by the unordered partition of the four coefficient positions between the two pair variables, gives
\[
 v^{\mathsf T}K_{A,C}v
  =\|F_{A,C}\|_2^2+\|F_{A,-C}\|_2^2+\langle D_A,D_C\rangle.
\]
Indeed the three splits of the multiset with labeled positions \(A,C,-A,-C\) are \((A,C)\mid(-A,-C)\), \((A,-C)\mid(-A,C)\), and \((A,-A)\mid(C,-C)\). Pair reversal and exchanging the two pairs leave each quadratic form unchanged. The evenness of \(D_C\) handles the sign on the last term. This counting remains valid when some coefficient values coincide.

By Cauchy–Schwarz the third term is at least \(-\|D_1\|_2^2\). For \((A,C)=(1,1)\) the expression is exactly \(\|F_{1,1}\|_2^2+2\|D_1\|_2^2\). Consequently
\[
 v^{\mathsf T}Tv\ \ge\ 3\big(\|F_{1,1}\|_2^2+2\|F_{2,-1}\|_2^2\big).
\]
The three distinct completions of a pair are \((a+b)/2,2a-b,2b-a\), since \(p>3\). Thus \(Bv=F_{1/2,1/2}+2F_{2,-1}\). Rescaling the output argument preserves the norm of \(F_{1,1}\). The inequality \(\|f+2g\|^2\le3(\|f\|^2+2\|g\|^2)\) proves the claim.

## The forced entries have bounded total error

Use \(1,Z_i,Z_aZ_b\ (a<b)\) as a basis of multilinear quadratics. The constant block is \(1\) with zero off-block entries. The singleton block is the identity. Its cross block with pairs is \(-\eta B\), by the prescribed third moments and pair independence. The pair block is \(I+\eta^2T+E\), where we now prove
\[
 \|E\|_{\rm op}\le 6\tau(1-\tau)+33\tau^2+216\tau^3.
\]

* The diagonal entry of the actual pair block is one by Boolean reduction and pair independence. For two pairs with just one common vertex, use \(Z_a^2=1+\gamma Z_a\), \(\gamma=(1-2q)/\sigma\). The actual entry is \(-\gamma\eta\) exactly if the three distinct points make a progression, and zero otherwise. For a fixed pair there are at most six such neighboring pairs, and \(\gamma\eta=\tau(1-\tau)\).
* For four distinct points containing \(h\ge1\) progression triples, expansion of the centered fourth moment gives \((h-1)q^4/\sigma^4=(h-1)\tau^2\). For each row \(a\ne b\), the sum of \((h-1)\) over these unordered columns is at most 33. There are twelve labeled progression forms (choose the omitted vertex and the midpoint), and \(h-1\le {h\choose2}\). Each pair of satisfied forms has different omitted vertices, since distinct points have a unique midpoint within any progression triple. Its two rows are linearly independent. For fixed distinct \(a,b\), they admit at most one ordered pair \(c,d\). Indeed if their two-column matrix in \(c,d\) is singular, elimination gives a nonzero row supported on \(a,b\); its coefficients sum to zero, forcing \(a=b\). Thus there are at most \({12\choose2}=66\) contributions before identifying the two orders of the distinct output pair. The summand is symmetric in those two indices, giving at most 33 on unordered columns.
* The term \(\eta^2T\) needs to be removed on all repeated or progression-containing four-tuples. Fix one of the weighted defining four-variable forms for \(T\). All its coefficients are units. Among repeated tuples it can contribute to at most four columns in a prescribed row, by choosing which of \(c,d\) equals which of \(a,b\), after which the remaining variable is unique. Among four distinct points with a progression, combine its row with one of the twelve progression rows. They are independent since the progression row has a zero coefficient and the four-variable row has none. The same elimination argument gives at most twelve columns. Summing over all forms with their weights gives at most \(16\cdot27=432\) on ordered columns in each row. Since the complete tensor and the exceptional set are symmetric under exchanging the two output indices, and equal output indices are excluded, this gives at most 216 on unordered columns.

On every other entry \(E=0\). The stated operator bound follows from the absolute row-sum bound and symmetry. At \(q=1/12\) we have \(\tau=1/11\) and the bound is \(6/11+27/11^2+216/11^3=1239/1331<1\). Therefore the Schur complement of the singleton identity,
\[
 I+\eta^2(T-B^{\mathsf T}B)+E,
\]
is positive definite. This proves positivity for the square of every real polynomial of degree at most two, with arbitrary global support.

## Linear edge inequalities and four-point distributions

The same functional handles the customary linear inequalities \(L_e=2-\sum_{i\in e}X_i\ge0\) in the degree-four quadratic-module formulation. In the independent Bernoulli reference distribution the matrix of \(\mathbb E[L_e P^2]\) on \((1,Z_i)\) has diagonal entries \(2-3q\) outside the edge and at the constant coordinate, and \(1-q\) inside the edge. Its only off-diagonal entries are \(-\sigma\) from the constant to the three edge vertices, of operator norm \(\sqrt3\sigma\). Replacing the moments by our functional adds \(\sigma\eta\) times the sum of three adjacency matrices, one for each \(i\in e\), whose edge pairs complete a progression with \(i\). Each adjacency matrix has maximum degree at most three. The smallest eigenvalue is therefore at least \(1-q-\sqrt3\sigma-9\sigma\eta>0\) at \(q=1/12\). For \(X_i\ge0\) and \(1-X_i\ge0\), Boolean reduction gives the corresponding localizers directly by squaring \(X_iP\) or \((1-X_i)P\).

All moments also give consistent actual probability distributions on each set of at most four vertices. To verify this, expand the probability of a given assignment by inclusion–exclusion. For four specified positives the entry is \(y_4\ge0\). For any four-set, \(y_4\le q^3(q+27q^2/(1-q))=(19/66)q^3\). A specified triple of positives has \(y_3=q^3\) or is a forbidden triple with \(y_3=y_4=0\). For two, one, or zero specified positives, lower bounds on the full-assignment mass are respectively \(q^2-2q^3\), \(q-3q^2-q^3\), and \(1-4q-4q^3\), all positive. Marginalization gives the distributions on fewer points. In particular, these are genuine probabilities on progression-free local assignments.

One can also multiply any linear edge inequality by an arbitrary assignment indicator on up to three coordinates, as in the order-four Sherali–Adams relaxation. Given such a positive-probability assignment with three positives, any additional point has conditional probability at most \(19/66\). With \(k\le2\) positives its conditional probability is at most \(q/(1-3q)\), since the joint numerator is at most \(q^{k+1}\) and the conditioning probability is at least \(q^k(1-3q)\) by the union bound. Each bound is less than one half. If the edge already contains two specified positives, its third vertex has zero conditional probability by the progression ideal. With at most one specified positive its conditional expected occupancy is at most two. Assignments of zero mass have zero probability for each extension by positivity of the four-point laws. This proves all the asserted lifted inequalities.

## Relation to earlier cyclic computations

Sjöland studies the minimum number of progressions at prescribed cardinality in cyclic groups. His Corollary 2.4 treats a restricted cubic certificate, and Sections 6, 8 and 9 describe the stronger degree-five computations for small primes and the open asymptotic behavior of those relaxations. His fixed-cardinality constraints and the degree-five localizing matrices differ from the objective relaxation proved here. [Sjöland, *Enumeration of three term arithmetic progressions in fixed density sets*, arXiv:1408.1063v3](https://arxiv.org/pdf/1408.1063)
