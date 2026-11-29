# Sparse links improve local consistency for the four-term progression relaxation

Fix a positive exponent ε<1 for which r₄(v)/v ≤ C exp(−c(log v)^ε) at every sufficiently large v. For the Boolean four-term-free moment rule, a feasible density at level t is

```
q = κ (log t)^ε / t.
```

Here κ>0 is sufficiently small and t tends to infinity. The ordinary polylogarithmic four-term bound already gives q=κ log log t/t. The local lower bound for adding a compatible pair of new sites is (1−o(1))q², uniformly in all pin assignments. In the parallel-triple suppression relaxation this yields an obstruction through levels of order y^{−(1+δ)/2}(log(1/y))^ε. An explicit star shows the same raw moment rule always requires q=O(log t/t), even on an integer interval of quadratic size in t. [Green and Tao's polylogarithmic four-term bound](https://arxiv.org/abs/1705.01703) [Quasipolynomial bounds for arithmetic progressions](https://github.com/openai/math/tree/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026)

## Uniformly sparse links after arbitrary positive pins

Let S,Z be disjoint finite sets of integers with |S|+|Z|≤t, and suppose S contains no proper four-term progression. Put M(I)=q^{|I|} for independent I and M(I)=0 otherwise. The local atom with ones on S and zeros on Z has mass

```
p(S,Z) = Σ_{J⊆Z} (−1)^|J| M(S∪J).
```

Remove from Z every point z for which S∪{z} already contains a progression, obtaining Z′. Terms containing any such z vanish. On Z′, a forbidden edge is the portion outside S of a four-term progression in S∪Z′. Every edge has size 2, 3 or 4. Two integer points and their two specified slots determine a four-term progression. Consequently the total number of edges is O(t²).

Write E(S) for the number of solutions to a+b=c+d in S. The number of two-point edges is at most C√(t E(S)). Indeed such an edge arises from a progression with two specified positions in S and a third point in Z′. There are constantly many choices of these three slots. Each choice yields a relation αu+βv=γz with nonzero fixed integer coefficients, u,v∈S and z∈Z′. Once u,v are fixed the progression and hence the edge are determined. Cauchy–Schwarz gives

```
Σ_{w∈γZ′} (1_{αS}*1_{βS})(w) ≤ √|Z′| · ||1_{αS}*1_{βS}||₂ ≤ √(t E(S)).
```

For the last inequality the squared convolution norm is the inner product of the difference representation functions of αS and βS. Each function has squared norm E(S).

For completeness, E(S) ≤ C t³ exp(−c₁(log t)^ε), uniformly in the surrounding interval. For s=|S|>0 put η=E(S)/s³. The quantitative energy form of the Balog–Szemerédi–Gowers theorem gives B⊆S of size b≥c√η s with |B−B|/b≤Cη⁻⁴. The progression-free difference-set bound gives |B−B|/b≥c(r₄(b)/b)⁻¹/⁴. Thus η≤C(r₄(b)/b)^{1/16}. If s≤t^{3/4} or η≤t^{−1/4}, the direct estimate E(S)=η s³ suffices. Otherwise b≥c t^{5/8} and the four-term bound proves the claim. In particular, with suitable c₂>0 the number of two-point edges is at most C t² exp(−c₂(log t)^ε). The same calculation using r₄(b)/b≤C(log b)⁻ᵃ gives C t²(log t)⁻ᵃ′ for some a′>0. [Reiher and Schoen, Theorem 1.2](https://arxiv.org/abs/2308.10245) [Ruzsa's difference-set bound in Schoen, Theorem 1](https://doi.org/10.1007/s11139-025-01157-9)

## Negative fugacity and the ratio of two local atoms

Let m=|Z′|, K=tq, and n_j count the link edges of size j. The difference between p(S,Z)/q^{|S|} and the unrestricted sum (1−q)^m is bounded in absolute value by

```
Σ_e q^{|e|}(1+q)^{m−|e|} ≤ exp(K) [n₂q²+n₃q³+n₄q⁴].
```

This follows by charging each excluded subset to any edge it contains and summing absolute weights. For q≤1/2, (1−q)^m≥exp(−2K). Therefore the relative error is at most

```
C exp(3K) [K² exp(−c₂(log t)^ε) + (K³+K⁴/t)/t].
```

With K=κ(log t)^ε, where 3κ<c₂, this tends to zero uniformly. In the polylogarithmic version use K=κ log log t. For two compatible new positive pins A, disjoint from S∪Z, the permitted zero sites for S∪A form a subset of those for S. The unrestricted factor (1−q)^{|Z′|} can only increase. Thus in every degree-allowed extension

```
p(S∪A,Z)/p(S,Z) ≥ (1−o(1))q^{|A|}.
```

The same holds for any fixed number of compatible positive pins. A forbidden S has zero mass for all of its extensions. The degree-six Boolean SOS correction changes only independent six-site raw moments, by O(q⁷) per moment. For |S|=a≤6 the absolute atom error divided by qᵃ is at most Cq(1+K)^6, and it vanishes for a>6. As exp(2K)q(1+K)^6=o(1), the corrected sequence keeps the uniform relative bounds and every required pin ratio. [Degree-six correction and the density localizer](LocalH2MomentAudit.md)

## An explicit lift for all the tested displacements

Put b=⌊N/8000⌋, W=29b+40 and G=2W+1. The fixed templates P_r for 0≤r<29 each inject modulo 29 and contain no proper cyclic four-term progression. For r≠0, P_r consists of the six integers js_r and r+js_r for j=0,1,2 and some s_r∈{1,2,3,4}. For r=0 use P₀={0,1,2}. Use distinct labels ℓ_r from the ternary numbers in [0,121] with digits 0 or 1. These labels contain no nonconstant three-term progression. On the physical interval define

```
X_{1+Gℓ_r+29i+a}=Y_i  for 0≤i<b and a∈P_r,
```

and put every unused coordinate equal to zero. All represented sites are distinct. In fact labels lie in separate blocks, and within one block P_r injects modulo 29. Every local coordinate lies in [0,W], and the maximum physical coordinate is at most 243W+122≤7047b+9842≤N for sufficiently large N. A four-term progression supported on represented sites projects to a progression in the labels because its consecutive second differences in local coordinates have absolute value ≤2W<G. Thus it has just one label. Its difference is zero modulo 29 and it uses a single member of P_r at all four sites. Its image is a proper four-term progression in the high variable i. This proves all required zero constraints. [Explicit 29 templates and their checks](../EveryShift.md)

Write the displacement d≤max(1,⌊N/10⁶⌋) as 29h+r. In block r the stated pairs of triples give at least b−h starts, whose monomials reduce to Y_iY_{i+h}. Here b−h≫N with an absolute constant, and h=0 gives Y_i²=Y_i. Any physical pin cylinder reduces to zero or to a cylinder in at most t distinct high variables. Of the possible i, all but O(t²+1) give a high pin set {i,i+h} disjoint from the cylinder and compatible with its positive sites. A mixed forbidden progression with at least two already-pinned sites is fixed by those sites and their slots. A progression with just one already-pinned site cannot be completed with at most two new sites. Likewise the unit triples from block zero give T₁² at least a constant times N²q² under every allowed localization, by choosing two successive good singletons. Consequently the six-point inequalities, the richness inequality, and the high-density branch all hold in the specified relaxation. For the last claim the physical size is exactly 171ΣY_i. Apply the cubic localizer argument to the sum of b independent-to-degree-three high coordinates. At an actual first crossing Behrend's lower bound gives y≥exp(−C√log N), so the indicated t is N^{o(1)} and both t²=o(b) and t³=o(b) hold. The coefficient implicit in t may depend on δ and D. The result concerns the Boolean formulation with the displayed input constraints and the chosen branch s_r at each d.

## A star bounds the possible gain for the raw moments

Choose distinct positive integers a₁,…,a_m in [1,Cm²] so that no nontrivial relation among at most three distinct chosen numbers has nonzero integer coefficients of absolute value at most 12. To construct them greedily, a nonzero coefficient on a new point fixes its value from at most two old points and a bounded choice of coefficients. Fewer than C₀m² possible values are excluded at each step. Choose C>C₀+1. This makes all equalities of the form x+z=2y among sites in {0,aᵢ,2aᵢ,3aᵢ} lift to formal coordinate identities after identifying aᵢ with the ith standard basis vector. Translation by 1 places the whole construction in a positive interval of length O(m²).

Pin S={2aᵢ,3aᵢ:1≤i≤m} to one and Z={0,a₁,…,a_m} to zero. A four-term progression in the formal vectors either stays on one axis or has all four sites equal. Indeed a varying coordinate must take four different values, hence takes 0,1,2,3 in order or in reverse. Three of its values are nonzero, forcing every other coordinate to vanish at these three sites, hence at the fourth. Without the center, S together with any selection of leaves is independent. With the center, each selected leaf creates the progression 0,aᵢ,2aᵢ,3aᵢ. The link is precisely a star and its normalized atom equals (1−q)^m−q. Nonnegativity forces q≤exp(−mq), so mq≤W(m)≤log(m+1). Taking m=⌊(t−1)/3⌋ gives q=O(log t/t). For m≥4 every set appearing in this atom has more than six elements, so the same upper applies after the degree-six correction. This is an upper bound on this specific moment rule.
