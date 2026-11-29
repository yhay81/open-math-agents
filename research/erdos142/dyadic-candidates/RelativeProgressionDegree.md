# Recovering the dyadic density from the degree of an integer progression hypergraph

Fix k≥3 and an integer D≥1, and write ρₖ(D)=rₖ(D)/D. If S is any nonempty finite set of integers, let Tₖ(S) be its number of increasing proper k-term progressions. Define

* bₖ(D) as the infimum, over Tₖ(S)≤D|S|, of the largest fraction of S that can be retained with no such progression.
* χₖ(D) as the supremum of the fractional chromatic number of the k-term progression hypergraph on S, over sets in which each point belongs to at most D progressions.

The following constants work for all k≥3 and D≥1.

    (7/48)ρₖ(D) ≤ bₖ(D) ≤ ρₖ(D),
    1/ρₖ(D) ≤ χₖ(D) ≤ 48/(7ρₖ(D)).

No bound on the diameter or size of S is imposed. For every j both −log bₖ(2ʲ) and log χₖ(2ʲ) differ from log(2ʲ/rₖ(2ʲ)) by at most log(48/7). For the chromatic parameter this is a fractional coloring by actual independent sets. The chromatic number with integral color classes is a different question. This comparison complements the [density envelope on two interval lengths](FewProgressions.md).

## One circle sampling rule for all the inputs

Let B⊆{0,…,D−1} be a largest ordinary k-free set and put m=2D+1, w=1/(2m). In the circle take open arcs of width w around the points b/m for b∈B. Their union has mass μ=rₖ(D)w. Draw independently a uniform slope θ and a uniform translation u, and retain x∈S if u+xθ falls in that union. Each point survives with probability μ.

If an entire progression survives then its labels are all the same. Indeed the midpoint defects of its labels vanish modulo m, since the error in each three consecutive centers has absolute value less than 2w=1/m. Taking the labels as integers in [0,D−1] then eliminates modular wrap by the bound 2(D−1)<m. A nonconstant progression of labels, in either orientation, contradicts the choice of B. Inside a single arc the step has a unique small real representative h since w<1/2, and success in that arc permits a set of starts of measure (w−(k−1)|h|)₊. For a fixed original progression of nonzero difference d, the image start and dθ are independent uniform circle coordinates. Integration gives precisely μ w/(k−1) as the probability the whole progression survives. This adapts the earlier circle extraction for three terms. [Difference-sensitive version and credits](RelativeBohrExtraction.md)

Remove one point of each surviving progression. The expected size left is at least μ(|S|−Tₖ(S)w/(k−1)), so bₖ(D)≥μ(1−Dw/(k−1))≥(7/48)ρₖ(D), since μ≥ρₖ(D)/6 and Dw/(k−1)≤1/8. In the other direction take S=[D], whose Tₖ(S)≤D|S| and largest free size is rₖ(D).

For the fractional bound instead remove all points in any surviving progression. If each vertex has degree at most D, the union bound gives that every individual vertex survives this second deletion with probability at least μ(1−Dw/(k−1))≥(7/48)ρₖ(D). Scale the resulting distribution on independent sets by the reciprocal of that lower bound to obtain a fractional coloring. This also gives a free subset retaining the same fraction of any prescribed nonnegative vertex weight.

For the opposite bound take S=[D]. Each vertex x belongs to at most D−1 progressions. Indeed for its possible index i=0,…,k−1 the number of choices for the step is bounded by min((x−1)/i,(D−x)/(k−1−i)), omitting a term with denominator zero. The sum of these bounds is concave in x and symmetric about (D+1)/2, hence attains its maximum there. At the center its value is (D−1)/2 times the sum of the reciprocals of max(i,k−1−i). When k=2m this sum is at most 2m/m=2. When k=2m+1 it is at most 1/m+2m/(m+1)≤2. The fractional coloring costs at least D/rₖ(D) by summing its vertex constraints. This proves the bounds with the displayed absolute constants.
