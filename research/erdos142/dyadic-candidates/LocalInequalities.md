# How large must a linear inequality be to prove a sharp dyadic upper bound?

Let rₖ(N) be the greatest size of a subset of [N] having no k-term arithmetic progression with positive common difference, for k≥3. For 1≤t≤N introduce one real variable xᵢ per integer. Impose every linear inequality involving at most t variables that holds for all progression-free subsets of [N]. Denote the largest possible sum of the xᵢ by Uₖ(N,t).

For every k≥3,

    N rₖ(t)/(5t−3) ≤ Uₖ(N,t) ≤ ⌈N/t⌉ rₖ(t).

In particular for dyadic N=2ʲ and t=2ʰ, the strongest upper estimate obtainable by this relaxation is within a factor five of 2ʲ rₖ(2ʰ)/2ʰ. The bound allows negative coefficients, arbitrary choices of indices with arbitrarily large gaps, and an unlimited number of inequalities. Deducing a bound from integrality, products of variables, or a case split introduces additional information.

## A random subset giving the same marginal at every index

On any S⊂[N] with |S|≤t, the restriction of an integer feasible point is the indicator of a progression-free subset of S. Conversely each such indicator extends by zero. Thus it suffices to represent the same constant vector on each S as a convex combination of these indicators.

Fix a k-term-free set B⊂{0,…,t−1} of size rₖ(t). Put q=2t−1 and use the circle ℝ/ℤ. For each b∈B take an open interval of length 1/(2q) centered at b/q. Choose independent uniform circle elements u,θ and send n to u+nθ. In each interval containing images of S, retain one of their indices uniformly at random. All other indices are omitted.

If a k-term progression of retained indices existed, let bᵢ be the labels of their intervals. For every consecutive triple bᵢ−2bᵢ₊₁+bᵢ₊₂ is congruent modulo q to a real number of magnitude strictly less than one. This follows by multiplying the three circle coordinates by q and bounding the four error terms by 1/4 each. The integer is consequently zero modulo q, and its absolute value is at most 2(t−1)<q. All the bᵢ form an ordinary progression in B. A nonzero difference contradicts the choice of B; a zero difference would put every image in a single interval where only one index survives.

For distinct indices x,z, the two circle images are independent. Indeed the map (u,θ)↦(u+xθ,u+zθ) is a surjective torus homomorphism and sends Haar measure to Haar measure. Conditional on the image of x lying anywhere in a selected interval, the expected number K of other images in that same interval is at most (t−1)/(2q). Convexity of 1/(1+K) shows that the survival probability of x is at least

    (rₖ(t)/(2q)) / (1+(t−1)/(2q)) = rₖ(t)/(5t−3).

An independent thinning of each index equalizes all the marginals to this lower bound. The expected indicator vector now works on this S, including for inequalities with coefficients of either sign. This proves the lower bound on U. For the upper bound partition [N] into consecutive blocks of at most t points. On each block the sum is at most rₖ(t), a valid inequality in this relaxation.

The theorem of Komlós, Sulyok and Szemerédi compares the largest relation-free subset of any t integers to that in [t]. The explicit random construction above supplies the simultaneous one-point probabilities needed here. [Komlós, Sulyok and Szemerédi, *Linear problems in combinatorial number theory* (1975)](https://real-j.mtak.hu/7423/1/MTA_ActaMathHung_26.pdf)

## Consequences for matching on the powers of two

Write ρₖ(h)=rₖ(2ʰ)/2ʰ. If a construction gives ρₖ(h)≥2^{−(b+o(1))h^β} and a proposed upper profile is 2ʲ·2^{−(a+o(1))j^β}, with a,b,β>0, then a proof consisting of the above inequalities must have

    liminf h/j ≥ (a/b)^(1/β).

Indeed Uₖ(2ʲ,2ʰ)≥2ʲρₖ(h)/5, and taking logarithms gives the result. A fixed h cannot certify decaying density. Polynomial factors in the candidate do not change the implication. To prove a matching exponent and leading coefficient for the current five-term construction, the inequalities must reach sets of 2^{(1−o(1))j} indices. This is a statement about the number of indices touched by an individual linear inequality. The construction cost b=4.997128904369332… comes from a separate five-term lower bound. [Five-term construction](AsymmetricTerminalBlock.md)

For three terms, Behrend's lower bound gives ρ₃(h)≥exp(−C√h), and Raghavan's Theorem 1.4 gives ρ₃(j)≤exp(−c(j/log j)^(1/6)) for large j. Thus if h=o((j/log j)^(1/3)), the ratio of the optimum of the local relaxation to the true r₃(2ʲ) tends to infinity. This conclusion uses the published theorem statement in the cited preprint independently of any proposed event improvement. [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1) · [Behrend-type lower bound, EHPS](https://arxiv.org/abs/2406.12290)

## An exact example at every dyadic length from eight onward

For N=2ʲ with j≥3 one has U₃(N,3)=2N/3. The constant vector 2/3 satisfies all three-index conditions: on a triple forming a progression choose uniformly a two-element subset; on a three-element set without a progression use independent indicators of mean 2/3. For the upper bound tile the interval by consecutive blocks of eight. In a block numbered 0 through 7 use these eight triples,

    012, 024, 036, 123, 147, 357, 456, 567.

Every triple is arithmetic and each vertex occurs three times. Adding the eight valid inequalities and dividing by three proves the upper bound on a block. Repeating the argument over all blocks gives equality. The actual r₃(2ʲ) has density tending to zero.

## The exact first-order optimum at every fixed support size

For each set S of at most t distinct integers, let c(S) be the largest c such that there is a distribution on its k-term-free subsets with every inclusion probability equal to c. This is the reciprocal of the fractional chromatic number of its progression hypergraph. An equivalent finite dual formula is

    c(S) = min over w≥0, ∑w=1 of max over independent I⊂S of ∑_{i∈I}wᵢ.

This follows from finite minimax and independent thinning to equalize the marginals. Put κₖ(t)=min c(S) over these integer sets. There are only finitely many labeled hypergraphs on at most t vertices, so the minimum is attained and rational. κₖ(t)N is feasible for every N. If an attaining set S lies in {0,…,D}, extend every feasible x by zero outside [N]. For every integer translate of S the weight cut of its dual optimizer remains valid. On a translate meeting the boundary this follows by restricting to the vertices inside [N] and extending an independent subset by zero. Sum the inequalities for shifts 1−D through N. Each xᵢ receives total weight exactly one. Therefore

    κₖ(t) N ≤ Uₖ(N,t) ≤ κₖ(t)(N+D).

One may take D≤7^((t−1)/2). To see this, order an attaining configuration, translate its smallest value to zero, and write its other m−1 coordinates as real variables. Record that consecutive differences are at least one. For every triple in increasing order record a zero midpoint defect as an equality, and every nonzero one as a signed inequality with right side one. The integer configuration satisfies the system. Minimize its last coordinate. Its optimal face is compact because all coordinates lie between zero and the last, so it contains a vertex. Choose m−1 independent tight rows there. The determinant is a nonzero integer. Cramer's rule expresses the coordinates with this common denominator. Replacing a column by the right sides increases the squared Euclidean norm of each row to at most seven. The determinant bound gives numerators at most 7^((m−1)/2) in magnitude. Clearing the positive denominator preserves strict ordering, all midpoint equalities and all their signs. This preserves every k-term progression, as its consecutive triples must be midpoints. The resulting integer set has the required diameter; a singleton is immediate. In particular for fixed t the linear asymptotic equivalent here is κₖ(t)N. The case t=3 above gives κ₃(3)=2/3.

Even requiring the local distributions to agree on every pair of points leaves a quantitative obstruction. The construction for that statement uses a different local embedding. [Pairwise-consistent relaxation](PairConsistentCuts.md)

For four-index inequalities the same 2N/3 optimum holds at every dyadic N≥8. For both five and six indices it is exactly 4N/7 at every dyadic N≥32. These finite values follow from exact classification of all integer configurations of up to six points and a positive cover by weighted copies in a 32-point block. [Classification, proofs and replay](local-three-small-constants.md)
