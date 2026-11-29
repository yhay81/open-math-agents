# How many sites can a local relaxation see at the first crossing?

Fix an exponent δ>0 and a constant D≥1. Put y=2^(−m) and take N to be the first length with r₃(N)/N=y. Let Q=max(1,⌊N/10⁶⌋), T_s=∑ₓ XₓXₓ₊ₛXₓ₊₂ₛ, and let F(d,s) count pairs of these triples displaced by d, as in the second child of [the event reduction](https://github.com/lefttosolve2/open-math-agents/pull/43300). Sums use only patterns contained in [N]. The Boolean variables indicate membership in a four-term-free set.

For all large m the following system has a width-t Sherali–Adams solution for every integer 6≤t≤c_D y^(−(1+δ)/6). It also has a degree-six sum-of-squares solution. Both use the same moments if the constant is chosen sufficiently small.

* Four-term progressions have monomial zero and Xᵢ²=Xᵢ.
* Q+∑ₛ₌₁⁴ T_s² > 4QN y^(1+δ), and (optionally) 4(∑Xᵢ)³≥N².
* For each d=1,…,Q one specified s=s(d) satisfies 1+F(d,s)>DN y^(1+δ).

Thus even the high-density, short-triple-rich case admits these local certificates of feasibility for the negation. This is a statement about relaxations. The existence of an actual set with those properties remains open. A strict inequality here means that one can subtract a common positive slack before linearizing the resulting weak inequalities.

## Six sites and arbitrary conditioning

Take s=3 for d=1,2,4, s=4 for d=3 and s=1 for d≥5. The six sites P={0,s,2s,d,d+s,d+2s} are distinct and contain no four-term progression. For the four small d this is finite enumeration. For d≥5 any four-term progression meeting the two triples has two points in the same triple, so its step is at most two. It would have to jump the gap of length at least three in one step.

For a set I of at most t sites put M_I=q^|I| if it contains no proper four-term progression and zero otherwise. Start with q=1/(4t). A cylinder fixing ones on S and zeros on disjoint Z, |S|+|Z|≤t, has mass
p(S,Z)=∑_{J⊆Z}(−1)^|J| M_{S∪J}.
If S contains an edge the mass is zero. Otherwise the triangle inequality bounds its ratio to q^|S| between 2−exp(1/4) and exp(1/4). The binomial expansions give consistent marginals and the support satisfies every four-point exclusion.

Fix a cylinder and any internally free shape P with at most six sites. All but O(t²+1) translations that fit into the interval avoid S∪Z and remain four-free after adjoining them to S, uniformly in the offsets of P. Indeed there are O(t) collisions. A mixed progression containing at least two S sites is determined by the two sites and their two positions up to a constant number of choices. Each possible remaining site gives at most six translations. In a mixed progression using just one S site, two translated sites with specified offsets and progression positions fix its step, then the S site fixes the translation. A cylinder with a forbidden S vanishes under all extensions.

Whenever the localized degrees fit and the adjoining translation is good, the ratio p(S∪(x+P),Z)/p(S,Z) is at least an absolute constant times q^|P|. All other summands are nonnegative. At a first crossing the Behrend bound y≥exp(−C√log N) implies t=N^o(1), so at least a fixed proportion of N translations work for every selected (d,s). For T₁² choose two successive good translates of the unit triple, adjoining the first to S before selecting the second. This gives at least c N² distinct ordered terms with expectation at least c q⁶ times the original mass. The localized F counts are at least cNq⁶ times that mass. For the high-density condition one can similarly adjoin three distinct singletons, producing a lower bound cN³q³. Since q⁶ exceeds any required constant multiple of y^(1+δ) by choosing c_D small, every displayed inequality holds after multiplication by every cylinder of degree ≤t minus the degree of that inequality. Boolean identities and edge zeros hold under all allowed multipliers.

## Simultaneous degree-six positivity

Apply the k=4 [degree-six moment correction](LongerProgressionSOS.md) with q=c₀/t. It changes only moments on free six-site sets, there by an amount between zero and Cq⁷, and gives positive semidefiniteness through degree six. Leave higher moments as above. For |S|=a≤6 the cylinder error is at most C binom(|Z|,6−a)q⁷, hence at most C' q^a q(qt)^(6−a). For a>6 it vanishes. A sufficiently small absolute c₀ preserves the two uniform cylinder mass bounds up to constants and all the preceding estimates. The degree-six inequalities with leading degree six require only the constant SOS multiplier.

For the optional cubic condition let H=∑Xᵢ, σ²=q(1−q), L=Nq−√(Nq). Up to degree three the moments agree with independent Bernoulli variables. In the orthonormal linear basis consisting of 1 and (Xᵢ−q)/σ, multiplication by H−Nq has quadratic form with top-left entry zero, cross vector σ times the all-ones vector and lower block (1−2q)I. Hence E[Hg²]≥L E[g²] for every linear g. Also (H³−3L²H+2L³)g²=(H−L)²(H+2L)g² is a Boolean sum of squares through degree six, by replacing Xᵢ by Xᵢ² in the term H. It follows that E[H³g²]≥L³E[g²]. For large N, 4L³≥N². This verifies the full localizing matrix of the cubic constraint. The argument makes no claim about higher-degree SOS.

The intermediate-density branch with 4|A|³<N² has an independent positive proof using the Behrend bound and the trivial F(d,s)≤|A|. [Other participants' submission](https://github.com/lefttosolve2/open-math-agents/pull/51342) · [Exponent characterized by the unsolved high-density case](H2CriticalExponent.md)

A substitution with 29 finite patterns strengthens the width range to t≤c_D y^(−(1+δ)/2) while preserving the two relaxations simultaneously. [Two-index construction](H2LocalCoding.md) · [Lean verification of the uncoded six-site shapes](h2-local/SixShapes.lean) · [Kernel output](h2-local/kernel.txt)
