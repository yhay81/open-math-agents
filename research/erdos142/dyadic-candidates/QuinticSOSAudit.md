# Independent check of the degree-five Boolean localizers

The argument in `QuinticSOS.md` gives the stated constant-density lower bound for the upper-bound relaxation with global quadratic squares, both Boolean atom localizers with quadratic-square multipliers, and linear progression inequalities with quadratic-square multipliers. The positivity conclusion is for this degree-five system. A slice equation fixing the number of selected points is an additional constraint.

## The matrix estimates

The affine and quadratic blocks with a fixed atom are formed in the other variables. Write z=q/(1−q), η=z^(3/2), and use the standardized Bernoulli basis. For three distinct remaining vertices with a permitted input pair, the centered third moment is Kηz U(i,w,a,b) on a free triple. On a forbidden triple it is η(ℓ−1), where ℓ is the number of link edges. This follows by expanding the three factors: the three conditional pair moments have ℓ omissions and the top moment is zero. The global contribution is −η for an ordinary progression. The difference has bounded row and column support apart from the displayed orbit term. At a repeated slot its first part is zero since the input pair is permitted.

For the fourth centered moment on distinct vertices J, expanding the Bernoulli factors gives the base term z² times the fourth Boolean difference of the independence indicator f, and the orbit error Kz³ times

```
(f(J)−1) U(J) + Σ_{R⊂J, |R|=3} (f(J)−f(R)) U(i,R).
```

Terms in the fourth Boolean difference require the union of a collection of forbidden edges to cover J. Two ordinary triples with distinct supports, or an ordinary triple plus a full orbit row, have a unique pair of outputs unless their two output projections are dependent. In that case the residual equation requires the two fixed inputs to coincide. In the interaction term containing the fixed i, the only new case has an ordinary progression on b,c,d paired with an orbit row on i,a,c,d. Dependence of the last two columns forces one of 2b=i+a, 2i=a+b, 2a=i+b, each an excluded input link. The companion `check_quintic_resonance_independent.py` enumerates these two elimination assertions exactly over all permutations. The coefficients have absolute value at most 2 and each two-by-two minor has absolute value at most 8, so the same rational rank conclusions hold at every prime greater than 128.

For a fixed input pair, each link realization fixes an output in at most three ways. An independent second relation fixes the other output. With only links and no internal link in either pair, a cover of the four vertices contains a perfect matching of the two inputs to the outputs. In an overlap ab,ad the identity Z_a²=1+γZ_a shows that any surviving term must satisfy a link between b,d, an ordinary triple on a,b,d, or a full orbit equation on i,a,b,d. Their unique output bounds give an absolute row sum O(z+Kz²). All conditional diagonal entries in the allowed pair basis are one. Symmetry supplies the column bounds.

The orbit kernel identity with the four pushforwards gives enough positive mass for the potentially large columns. In particular Bv is a rescaled sum-pushforward plus twice the skew pushforward, so Cauchy gives ||Bv||²≤5 N(v)² (the manuscript's 6 is sufficient). In the orbit cross term for ratios 2 to −1, rescaling the difference pushforward merely permutes its entries; its absolute value is bounded by the squared norm of that pushforward. Thus Kη² N(v)² absorbs an absolute multiple of η² N(v)². The bounds for the errors have absolute constants once Kz≤1. One can choose K first and q afterwards.

## Fixed links and resonant lines

In the quotient at X_i=1, a link ab forces X_aX_b=0 against every multiplier through degree two in the remaining variables. Its standardized form is

```
Z_a Z_b = −√z (Z_a+Z_b) − z.
```

The change from a quadratic P to its reduced representative P' is a linear combination of these null link products. Multiplication by P+P' has degree at most four before restoring X_i. Therefore the square has the same conditional expectation. The reduced constant is exactly c−z(Bv)_i and the singleton perturbation has norm O(√z ||v||), since every vertex lies in at most three links. The allowed quadratic block remains positive definite for small q by the stated lower diagonal and orbit bounds. Degenerate link monomials have consequently been correctly removed before applying Cauchy–Schwarz.

In ordered coordinates the link is the union of the three lines b−i=t(a−i), with t=−1,2,1/2. Distinct lines intersect only at the missing point (i,i). For L(a,b)=Aa+Cb, a nonresonant line gives an injective contribution in its output and hence ℓ² norm at most the norm of the input supported on it. If A+Ct=0, the entire output fiber L=(A+C)i is exactly the resonant line. Assign zero at that output first, an orthogonal projection, and then subtract the other link-line contributions off that output. This proves N(P_i v)≤C(N(v)+||v||). It also covers the orientations introduced by symmetrizing unordered pairs. For an independent-of-i quadratic, the conditional constant costs at most 2q c²+2η²||Bv||² after multiplying its square by q. The large second term costs O(1/K) in the global bound and all other terms cost O(q).

## The edge inequality

Fix a forbidden triple e. Products X_iX_j, i≠j in e, vanish upon multiplication by g=2−Σ_{i∈e}X_i, modulo the prohibited triple and Boolean equations through degree five. Thus in the edge form every quadratic is represented by P₀+ΣX_iP_i with P₀ quadratic and P_i affine-linear outside e. Cross products between those last summands vanish.

At two fixed positive sites, the at most three banned third points have standardized value −√z and contribute only a bounded shift to the constant. Other singles have mean zero, variance one, and sparse off-diagonal covariance −z or Kz²U(i,j,s,t). For each s, nonzero covariance is possible only at a bounded number of t: a triple equation with two known vertices, or an orbit equation with three known vertices. Thus Φ_ij(H²)≤C₂|H|² with an absolute C₂. Positivity follows by applying conditional quadratic positivity to X_j H, using X_j²=X_j.

Let A=Φ(P₀²), B=qΣ|P_i|². The pure terms are at least (2−3ε)A+B/2. Cauchy in Φ_i bounds qΦ_i(P₀P_i) using concentration for P₀ and the singleton estimate for P_i. For qΦ_i(P₀ X_jP_i), its second squared factor is qΦ_ij(P_i²), providing an extra √q. The total absolute cross contribution, including the factor two and the three sites, is at most 2C₃√(3εAB). Thus 3C₃² ε ≤ (2−3ε)/2 suffices. The constants here are independent of the final K,q. Take ε first, K large second, q small third. This also proves the claimed fixed-zero inequality by subtraction for any quadratic independent of that fixed variable; Boolean substitution handles one containing the fixed variable.

All checks above support the stated system. The resulting objective qN applies to the unrestricted-cardinality relaxation. The restriction from the cyclic field to the interval preserves each required condition by choosing p>2N sufficiently large.
